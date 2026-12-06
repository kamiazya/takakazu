# dimensioned-quantities

Quantities that carry their dimension, units with exact rational scales, and a checker of expressions with units that rejects an addition of incompatible operands and a conversion with a wrong factor. An accepted model is erased to an `f32` program of the shared IR, which has no units, and emitted as Rust and WESL through the shared checked lowerings; the units go to the manifest and to a comment. The candidate is the formula of the model of [`experiments/derive-rayleigh`](../derive-rayleigh/), `β = k / λ⁴`, written again by hand with units; there the units are prose. It is not that experiment's model, and the two are not proven to emit the same code.

The experiment depends on Lean core, the shared evidentc library and one module of [`experiments/fixed-point`](../fixed-point/) (`FixedPoint.Round`, the rounded integer quotient). It does not use mathlib.

## Design

**Dimensions.** `Dim` is a vector of seven integer exponents (length, mass, time, electric current, thermodynamic temperature, amount of substance, luminous intensity). The product adds exponents, and dimensions are an abelian group (`Dim.mul_assoc`, `Dim.mul_comm`, `Dim.one_mul`, `Dim.inv_mul_cancel`).

**Exact scalars.** Magnitudes and scales are rational numbers, so that `10^-6` is exact. Lean core v4.19.0 has no rational type with lemmas, so `Dimensioned/Rational.lean` defines `Q`: fractions of integers with a non-zero denominator, not normalised, up to cross-multiplication. Statements about `Q` are equalities of rational numbers. The inverse is total, with `0⁻¹ = 0`. `Q` has no order, so error bounds are stated on integers.

**Units and quantities.** A unit (`MUnit`) is a dimension and a non-zero scale, its size in the coherent unit of the dimension: µm is (length, `10^-6`). `Quantity d` is a quantity of dimension `d`, stored as its magnitude in the coherent unit. The dimension is an index of the type: `+` and `-` exist only as `Add (Quantity d)` and `Sub (Quantity d)`, and a product has the product dimension. `Quantity.of u x` is `x` units `u`, and `q.mag u h` is the magnitude of `q` in a unit `u` of its dimension.

**Scale conversion.** `convert u v x = x * scale(u) / scale(v)` is the magnitude in `v` of `x` units `u` (`mag_of_eq_convert`). It is exact, composes (`convert_trans`) and inverts (`convert_convert`).

**Numerical error, and its scope.** Code holds magnitudes in a finite representation. `Dimensioned/Round.lean` covers one, integer magnitudes: for units whose ratio of scales is `p / q`, `convRound mode n p q` is `n * p / q` rounded by a mode of `FixedPoint.divRound`, and `convRound_spec` states its distance from the exact converted magnitude: at most half a unit of the target for nearest-even, at most one unit for floor and toward zero. That statement is about unbounded integers. `convU32_floor` gives the scope in which the `u32` computation `(n * p) / q` is the floor conversion (`0 < q` and `n * p < 2^32`), and `convU32_overflow` an input outside it where it is not. The error of a conversion performed in binary32 is not proven.

**The checker.** `Expr` has variables, literals with a unit, `+`, `-`, `*`, `/` and an explicit conversion `conv a u p q`: "`a` in the unit `u`, which is the magnitude of `a` times `p / q`". `Expr.check` returns the unit of an expression or the reason for rejecting it. A sum needs two operands of one unit: different dimensions are a `dimMismatch`, one dimension and different scales a `unitMismatch`, and no conversion is inserted. A conversion needs a target of the operand's dimension and a written factor that is the ratio of the scales (`wrongFactor` otherwise). A model (`Model`) is a list of parameters with units, declarations, and a result with its declared unit.

**Why dimensions.** `Expr.den` is the quantity an expression denotes. The size of each unit in the coherent units is a parameter of it, so that the base units can be changed: `Model.den_gauge` proves that an accepted model denotes, under another choice of base units, the same quantity expressed in the new coherent unit. `mismatch_depends_on_base` is a rejected model, a length plus a time, for which that fails.

**Erasure.** `Model.toIr` drops the units: variables and the digits of literals stay, and a conversion by `p / q` becomes a multiplication by `p` and a division by `q`. `Model.erase_sound` proves that the erased program of an accepted model, evaluated over exact rational arithmetic, returns the magnitude, in the unit the checker found, of the quantity the model denotes. `Model.rust_sound` and `Model.wgsl_sound` carry that to the emitted functions. The generator runs the checker first and emits nothing for a rejected model.

**Affine units.** A temperature in degrees Celsius is a point of a scale with an origin, not a multiple of a unit. `Dimensioned/Affine.lean` keeps points (`Point d`) apart from differences (`Quantity d`): `point - point` is a quantity, `point + quantity` a point, and there is no `point + point`. An `AffineUnit` has a scale and an origin; readings convert by an affine map, and the difference of two readings converts by the scales alone (`AffineUnit.convert_sub`). Affine units are separate from the checker and the erasure, which know linear units only.

## The candidate

`rayleigh` (`Dimensioned/Instance.lean`) is `β = k / λ⁴` with the wavelength given in nm, `λ` in µm, `k = 0.00124062 µm⁴/km` and `β` in `1/km`:

```lean
def rayleigh : Model :=
  { params := [("wavelength_nm", Units.nm)]
    decls := [("lambda_um", .conv (.var "wavelength_nm") Units.um 1 1000)]
    result := .div (.lit 124062 8 Units.um4PerKm) (pow4 (.var "lambda_um"))
    resultUnit := Units.perKm }
```

The checker accepts it with the unit `1/km` (`rayleigh_check`). `lake exe generate rust` prints:

```rust
//! Generated by takakazu; do not edit.
//!
//! The model is written with units, which the unit checker accepted and which are erased
//! from this code: every value below is a bare f32 magnitude in the unit listed here.
//!   parameter wavelength_nm: nm (dimension {"length": 1}, scale 10^-9)
//!   declaration lambda_um: um (dimension {"length": 1}, scale 10^-6)
//!   result: 1/km (dimension {"length": -1}, scale 10^-3)
//! Names introduced by the rewrite of the shared library (cse_*) have no unit listed.
//! Lean theorems Dimensioned.Model.rust_sound and Dimensioned.Model.wgsl_sound: over exact
//! rational arithmetic the function returns the magnitude, in the unit of the result, of
//! the quantity the model denotes. The f32 rounding error is not proven.

pub fn rayleigh(wavelength_nm: f32) -> f32 {
    let lambda_um: f32 = (wavelength_nm) / (1000.);
    let cse_0: f32 = (lambda_um) * (lambda_um);
    (0.00124062) / ((cse_0) * (cse_0))
}
```

and the manifest (`lake exe generate manifest`) has the member

```json
"units": {
  "note": "the units that the unit checker found (Dimensioned.Model.check); they are erased from the code. dimension: the non-zero exponents of the base dimensions; scale: the size of the unit in the coherent unit of its dimension",
  "params": [{"name": "wavelength_nm", "unit": "nm", "dimension": {"length": 1}, "scale": "10^-9"}],
  "decls": [{"name": "lambda_um", "unit": "um", "dimension": {"length": 1}, "scale": "10^-6"}],
  "result": {"unit": "1/km", "dimension": {"length": -1}, "scale": "10^-3"}
}
```

The same model with a unit mistake is not emitted:

```
$ lake exe generate rust missing-conversion
missing-conversion: rejected by the unit checker: unit mismatch: one dimension, different scales (a conversion is missing)
$ lake exe generate rust wrong-factor
wrong-factor: rejected by the unit checker: wrong factor: the factor of a conversion is not the ratio of the scales
```

## Theorems

`lake env lean Axioms.lean` lists 93 names (two of them from other packages, `FixedPoint.divRound_err`, `FixedPoint.divRound_exact`, and two from the shared library). Each depends on axioms among `propext`, `Classical.choice` and `Quot.sound` only; no proof uses `native_decide`.

| Theorem | Statement |
|---|---|
| `Quantity.mag_of`, `Quantity.of_mag` | the magnitude in `u` of `x` units `u` is `x`; a quantity is its magnitude in `u` units `u` |
| `Quantity.mag_add`, `mag_sub`, `mag_mul`, `mag_div` | the magnitude of a sum, a difference, a product, a quotient is that of the magnitudes (in the product or quotient unit) |
| `convert_trans`, `convert_convert`, `convert_add` | `convert v w (convert u v x) = convert u w x`; `convert v u (convert u v x) = x`; `convert` distributes over `+` |
| `convert_int` | if `scale(u) * q = scale(v) * p` with `q ≠ 0`, then `convert u v n = n * p / q` for an integer `n` |
| `convRound_spec` | under the same hypothesis with `0 < q`: there is an integer `r` with `2 * |r| ≤ h * q` and `convRound mode n p q + r / q = convert u v n`, `h = 1` for nearest-even and `2` for floor and toward zero |
| `convRound_exact`, `round_trip_loses` | no error when `q` divides `n * p`; 1499 nm to the nearest µm and back is 1000 nm |
| `convU32_floor`, `convU32_overflow` | for `0 < q < 2^32` and `n * p < 2^32` the `u32` computation `(n * p) / q` is `convRound floor n p q`; for 5000000 µm to nm it is not |
| `check_add_iff`, `check_sub_iff` | `(a + b).check Γ = ok u ↔ a.check Γ = ok u ∧ b.check Γ = ok u`, and the same for `-` |
| `check_add_dimMismatch`, `check_add_unitMismatch` | a sum of accepted operands of different dimensions is a `dimMismatch`; of one dimension and different scales a `unitMismatch` |
| `conv_ok`, `conv_check`, `conv_wrongFactor` | `conv a u p q` is accepted, with `u`, exactly when `a` is accepted with a unit of the dimension of `u`, `p, q ≠ 0` and `scale(a) * q = scale(u) * p`; with `p, q ≠ 0` of another ratio it is a `wrongFactor` |
| `Model.den_gauge` | if `m.check = ok u`, then for every `Gauge` `G` and every list of inputs, `m.den` under the changed base is `G (dim u)` times `m.den` under the original one |
| `Model.erase_sound` | if `m.check = ok u` and `xs` has one magnitude per parameter, then `m.den xs = some v` and `m.toIr.evalWith exactOps xs = some (v / scale(u))` |
| `Model.erase_sound_mag` | the same with the typed quantity: there is `q : Quantity (dim u)` with `m.den xs = some q.val` and `m.toIr.evalWith exactOps xs = some (q.mag u rfl)` |
| `Model.rust_sound`, `Model.wgsl_sound` | the same for the function lowered from `m.toIr.rewrite.1` by `toRust?`, `toWgsl?` |
| `rayleigh_check`, `rayleigh_toIr`, `rayleigh_den`, `rayleighRust_sound`, `rayleighWgsl_sound` | the candidate is accepted with `1/km`; its erased program; the quantity it denotes; the two statements above for the emitted functions |
| `AffineUnit.convert_trans`, `convert_convert`, `convert_sub` | affine conversions compose and invert; `convert u v x - convert u v y` is the linear conversion of `x - y` |
| `Point.vadd_vsub`, `vsub_vadd`, `vadd_vadd`, `vsub_self` | the torsor laws of points and differences |

## Negative controls

Decided by the kernel (`decide`), in `Dimensioned/Instance.lean`, `Dimensioned/Gauge.lean` and `Dimensioned/Affine.lean`:

| Theorem | What is shown |
|---|---|
| `missingConversion_rejected` | the candidate with the wavelength in nm used as `λ` is a `unitMismatch` at the result, and on 1000 nm its erased program does not return the magnitude in `1/km` of the denoted quantity |
| `wrongFactor_rejected` | the candidate with the factor `1 / 100` is a `wrongFactor` |
| `addUmNm_rejected`, `addUmNmConverted_check` | µm plus nm is a `unitMismatch`, and on (1, 1) its erased program returns 2, the magnitude of the denoted quantity neither in µm nor in nm; with the conversion written the sum is accepted |
| `convAcrossDims_rejected`, `mismatch_rejected` | a time converted to a length, and a length plus a time, are `dimMismatch` |
| `mismatch_depends_on_base` | the length plus the time denotes 2 under metre and second and 1001 under millimetre and second, neither 1000 times 2 nor 1 times 2 |
| `difference_is_not_a_reading`, `convert_not_additive` | a difference of 10 °C is 10 K and 18 °F, which the affine conversion of the reading 10 °C does not give; the affine conversion is not additive |

Run by `check.sh`:

- `negative/AddDimensions.lean` adds two lengths, then a length and a time; `negative/AddPoints.lean` subtracts two points, then adds them. Each must fail to elaborate with exactly one error, a failure to synthesize `HAdd`, at the last declaration. This is an observation of the elaborator, with status tested.
- `generate rust MODEL` and `generate wesl MODEL` for the five rejected models must exit with code 1, print the checker's reason and write no code.
- Three mutated copies of the emitted Rust (the conversion factor 1000 changed to 100, the division of the conversion changed to a multiplication, the constant changed) must each make `vectors_cpu.rs` fail.
- `generate check` must report `f32_numeric_error`, which is not proven, as unmet; and the manifest with a wrong count of vectors must fail the verification of the tested claims.

## Claims

The manifest lists each claim with its status and evidence; the tested ones are verified against what `check.sh` observed (`tested-claims.txt`).

| Claim | Status |
|---|---|
| `dimension_group`, `exact_rational_scalar`, `quantity_operations`, `scale_conversion_exact` | proven |
| `rounded_conversion_error`, `word_conversion_scope` | proven |
| `checker_rejects_mismatch`, `denotation_independent_of_base_units` | proven |
| `erasure_sound_rust`, `erasure_sound_wesl`, `candidate_rayleigh_rust`, `candidate_rayleigh_wesl`, `negative_controls`, `affine_units` | proven |
| `incompatible_addition_rejected_by_types`, `point_addition_rejected_by_types` | tested (the Lean elaborator on one file each) |
| `generator_refuses_rejected_models_rust`, `generator_refuses_rejected_models_wesl`, `metadata_retained_rust`, `metadata_retained_wesl` | tested (the generator's output) |
| `rust_output_parses`, `wesl_output_validates`, `cpu_matches_vectors`, `cpu_mutants` | tested |
| `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` | assumed |
| `f32_numeric_error`, `gpu_values`, `not_covered` | unknown |

`rust_semantics_faithful` assumes that rustc computes the Rust AST's semantics over `Binary32.rne` on the emitted subset, up to the bits of NaN results: Rust does not fix them, so a NaN result is any NaN, with sign and payload unspecified (`Evidentc/Target/Binary32.lean`, section NaN results). `cpu_matches_vectors` compares the compiled Rust with the value of the lowered program in the IR's binary32 semantics (round-to-nearest-even, evaluated by compiled Lean), under bit equality up to NaN (`scripts/f32_results.rs`: the same bits, the sign of zero included, where neither result is a NaN, and a NaN for a NaN whatever its bits), on the inputs of `generate vectors`: the whole wavelengths 1, 2, …, 2000 nm and 2000 pseudo-random wavelengths `k / 1000` nm with `k` from 1000 to `10^9`, each the binary32 value nearest to the decimal. No expected result is a NaN, so the comparison is plain bit equality on these inputs; `vectors_cpu.rs` prints the counts. `check.sh` checks that a copy of the vectors with one expected result changed to a NaN fails with exactly one mismatch; the converse controls need an expected NaN, which the vectors do not have, and are left to the self-test of `scripts/f32_results.rs`, which `vectors_cpu.rs` runs first. It tests the code against the IR, not the units.

`wgsl_semantics_faithful` makes the same assumption for WGSL implementations on the emitted subset: that they compute the WGSL AST's semantics over `Binary32.rne`. This assumes more than WGSL guarantees (`Evidentc/Target/Wgsl.lean` lists the differences): WGSL fixes no rounding mode and may round each occurrence differently, so no single binary32 interface need describe an implementation; division is accurate only to 2.5 ULP (§ 15.7.4.1); literals are rounded twice (§ 3.5.2); operations may be reordered and fused (§ 15.7.5); subnormals may be flushed, the sign of zero ignored, and an overflow, an infinity or a NaN treated as an indeterminate value (§ 15.7.2). Under the assumption, the emitted WGSL computes the erased IR program over `Binary32.rne` (`Ir.F32Program.rewrite_toWgsl?_eval`); `Model.wgsl_sound`, stated over exact rational arithmetic, does not carry over (see `f32_numeric_error`). The WGSL is not run here, on a GPU or otherwise: naga only validates it.

## Not proven

- **The binary32 error of the emitted code.** The soundness of the erasure is stated over exact rational arithmetic (`exactOps`), which is not a model of `f32`. How far the `f32` result is from the exact magnitude is neither proven nor measured here: rounding, overflow, underflow, and a conversion factor that is not a binary32 value are all outside the statement. `experiments/derive-rayleigh` proves an error bound for the code it emits for the same formula; the two programs are not proven equal, so the bound is not carried over.
- **Division by zero.** `0⁻¹ = 0` in `Q`, so `x / 0 = 0` in the denotation and in `exactOps`. `erase_sound` holds with that convention; binary32 returns an infinity or a NaN instead. The checker does not reject a division by a quantity that may be zero.
- **The numerical error is proven for integer magnitudes only**, and `convRound` and the `u32` conversion are models: no emitted code uses them. `convRound` with `q = 0` has no stated meaning (the theorems assume `0 < q`), and `convU32_floor` is about natural magnitudes.
- **`convert`, `AffineUnit.convert` and `convRound` do not require the two units to have one dimension.** Their identities hold for every pair of units; only `Quantity.mag`, which takes a proof that the unit has the quantity's dimension, and the checker give a conversion a meaning.
- **A scale may be negative.** `MUnit` and `AffineUnit` require a non-zero scale only.
- **A `Gauge` may be zero.** The two laws admit the factor that is zero on every dimension, for which `den_gauge` holds and says nothing. Only gauges built from positive natural factors are constructed (`Gauge.ofExponent`, `Gauge.mul`); that these are all changes of base units is not stated.
- **Rejection by the types is an observation.** That `Quantity` values of different dimensions, or two `Point` values, cannot be added is the absence of an instance, shown by two files that fail to elaborate, not a theorem. The index is compared up to definitional equality: `Quantity (d₁ * d₂)` and `Quantity (d₂ * d₁)` for variables `d₁`, `d₂` are different types and need a cast, although the dimensions are equal (`Dim.mul_comm`).
- **`Frac` is not normalised**, and `Q` is a quotient: the generator prints a scale by searching for the equal power of ten from `10^-40` to `10^40`, and has no text for another scale.
- **The checker's limits.** Units with an irrational scale (degrees against radians) and fractional exponents cannot be written. Expressions have no negation and no negative literal. There are no functions that need a dimensionless argument. A conversion factor is a ratio of two naturals. A declaration that reuses a name is accepted as shadowing by the checker, while the lowering of the shared library refuses the program. The checker rejects a missing conversion; it does not infer one. Completeness of the checker (that every expression whose denotation is independent of the base units is accepted) is not claimed.
- **Input lengths.** `erase_sound` assumes one magnitude per parameter. `Model.den` on a list of another length binds a prefix of the parameters.
- **Metadata.** That the manifest and the comments state the units the checker found is checked on the generator's output for the one accepted model, not proven of the generator. Names that the rewrite of the shared library introduces (`cse_0`) have no unit recorded.
- **Affine units in models.** The checker and the erasure know linear units; a model that reads a temperature in °C cannot be written.
- **The printers** of the Rust and WGSL ASTs are not proven to print text that parses back to the same AST, and the emitted WESL is validated by naga, not run on a GPU.

## Searched before writing

Lean core v4.19.0 and this repository were searched for a dimension, unit or quantity type ("dimension", "Dim", "Quantity", "unit conversion") and for a rational type: core has `Std.Internal.Rat`, with operations and no theorems, and no `Inv` class. The copy of mathlib pinned by `experiments/derive-rayleigh` has rational numbers (`Rat`, with its field structure), `AddTorsor` and `CommGroup`, and no type of physical dimensions or units was found in it. This experiment stays on Lean core so that the checker can sit next to the shared IR, which does not depend on mathlib; the names follow mathlib's (`mul_inv_cancel`, `zpow_add`, `vadd_vsub`, `vsub_vadd`) so that `Q` can be replaced by `Rat` and the point laws by `AddTorsor`. The rounded quotient and its error bound are reused from `experiments/fixed-point` (`FixedPoint.divRound`, `FixedPoint.divRound_err`).

## Running

```bash
bash experiments/dimensioned-quantities/check.sh
```

needs Lean (the version in `lean-toolchain`), rustc 1.97.1 and naga-cli 30.0.2. Generated files go to `out/`, which is not committed: `lake exe generate rust > out/dimensioned_quantities.rs`, and likewise `wesl`, `vectors`, `manifest` and `cost`.
