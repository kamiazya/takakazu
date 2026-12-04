import Dimensioned.Erase

/-!
# The candidate: Rayleigh scattering with units

The model of `experiments/derive-rayleigh` computes the Rayleigh scattering coefficient at sea
level, `β = k / λ⁴`, from a wavelength given in nanometres, with `λ` in micrometres,
`k = 0.00124062 µm⁴/km` and `β` in `1/km`. There the units are prose. `rayleigh` is the same
computation written with units: the parameter is in nm, the declaration `lambda_um` converts it
to µm by the written factor `1 / 1000`, the literal `k` carries `µm⁴/km`, and the declared unit
of the result is `1/km`. The checker accepts it (`rayleigh_check`), and its erasure is the
`f32` program `lambda_um = wavelength_nm / 1000.0; 0.00124062 / ((lambda_um * lambda_um) *
(lambda_um * lambda_um))` (`rayleigh_toIr`). This module does not depend on
`experiments/derive-rayleigh` (which uses mathlib); that the two experiments emit the same code
is not proven.

`rayleighRust` and `rayleighWgsl` are the functions that the shared checked lowerings produce
from the erased program after the exact rewrite of the shared library; `rayleighRust_sound` and
`rayleighWgsl_sound` are `Model.rust_sound` and `Model.wgsl_sound` for them.

The other models are negative controls, each a mistake about units that the checker rejects,
with the reason:

* `missingConversion`: the wavelength in nm used where µm is meant (`unitMismatch` at the
  result: the dimension is right, the scale is `10¹²` times off), and its erased program
  does not return the magnitude of the denoted quantity in `1/km`;
* `wrongFactor`: the conversion written with `1 / 100` (`wrongFactor`);
* `addUmNm`: a length in µm plus a length in nm (`unitMismatch`), whose erased program returns
  2 on (1, 1), the magnitude of the sum neither in µm nor in nm; `addUmNmConverted`, with the
  conversion written, is accepted;
* `convAcrossDims`: a time converted to a length (`dimMismatch`);
* `Dimensioned.mismatch` (in `Dimensioned.Gauge`): a length plus a time (`dimMismatch`).
-/

namespace Dimensioned

open Evidentc

namespace Units

/-- `1/km`. -/
def perKm : MUnit := MUnit.coherent 1 / km

/-- `µm⁴/km`. -/
def um4PerKm : MUnit := (um * um) * (um * um) / km

end Units

/-- `λ⁴` as the product tree `(λ · λ) · (λ · λ)`. -/
def pow4 (a : Expr) : Expr := .mul (.mul a a) (.mul a a)

/-- Rayleigh scattering at sea level: `β = k / λ⁴`, `λ` the wavelength in µm. -/
def rayleigh : Model :=
  { params := [("wavelength_nm", Units.nm)]
    decls := [("lambda_um", .conv (.var "wavelength_nm") Units.um 1 1000)]
    result := .div (.lit 124062 8 Units.um4PerKm) (pow4 (.var "lambda_um"))
    resultUnit := Units.perKm }

/-- The checker accepts the model, with the declared unit `1/km`. -/
theorem rayleigh_check : rayleigh.check = .ok Units.perKm := by decide

/-- The context of the result: the unit the checker found for the declaration, then the
parameter. -/
theorem rayleigh_ctx :
    rayleigh.ctx = .ok [("lambda_um", Units.um), ("wavelength_nm", Units.nm)] := by decide

/-- The erased program: the arithmetic on magnitudes, with no unit in it. -/
theorem rayleigh_toIr :
    rayleigh.toIr =
      { params := [("wavelength_nm", .f32)]
        body := []
        decls := [("lambda_um", .div (.var "wavelength_nm") (.lit 1000 0))]
        result := .div (.lit 124062 8)
          (.mul (.mul (.var "lambda_um") (.var "lambda_um"))
            (.mul (.var "lambda_um") (.var "lambda_um"))) } := rfl

/-- The quantity the model denotes on the wavelength `x` nm, in coherent units:
`k / λ⁴` with `k = 0.00124062 µm⁴/km` and `λ = x nm`. -/
theorem rayleigh_den (x : Q) :
    rayleigh.den MUnit.scale [x] =
      some (Q.ofNat 124062 / Q.ofNat (10 ^ 8) * Units.um4PerKm.scale /
        ((x * Units.nm.scale * (x * Units.nm.scale)) *
          (x * Units.nm.scale * (x * Units.nm.scale)))) := rfl

/-- The program the code is lowered from: the erased program after the exact rewrite of the
shared library. -/
def rayleighIr : Ir.F32Program := rayleigh.toIr.rewrite.1

theorem rayleighIr_checked : rayleighIr.checked = true := by decide

def rayleighRust : Rust.F32FnDef := rayleighIr.toRust "rayleigh"
def rayleighWgsl : Wgsl.F32FnDef := rayleighIr.toWgsl "rayleigh"

theorem rayleighIr_toRust? : rayleigh.toIr.rewrite.1.toRust? "rayleigh" = .ok rayleighRust := by
  show rayleighIr.toRust? "rayleigh" = _
  unfold Ir.F32Program.toRust?; rw [if_pos rayleighIr_checked]; rfl

theorem rayleighIr_toWgsl? : rayleigh.toIr.rewrite.1.toWgsl? "rayleigh" = .ok rayleighWgsl := by
  show rayleighIr.toWgsl? "rayleigh" = _
  unfold Ir.F32Program.toWgsl?; rw [if_pos rayleighIr_checked]; rfl

/-- The emitted Rust function, over exact arithmetic, returns the magnitude in `1/km` of the
quantity the model denotes, on every wavelength magnitude `x` (in nm). -/
theorem rayleighRust_sound (x : Q) :
    ∃ v, rayleigh.den MUnit.scale [x] = some v ∧
      rayleighRust.evalF32 exactOps [Sum.inr x] = some (v / Units.perKm.scale) :=
  rayleigh.rust_sound "rayleigh" rayleighRust rayleighIr_toRust? Units.perKm rayleigh_check [x] rfl

/-- The same for the emitted WGSL function. -/
theorem rayleighWgsl_sound (x : Q) :
    ∃ v, rayleigh.den MUnit.scale [x] = some v ∧
      rayleighWgsl.evalF32 exactOps [Sum.inr x] = some (v / Units.perKm.scale) :=
  rayleigh.wgsl_sound "rayleigh" rayleighWgsl rayleighIr_toWgsl? Units.perKm rayleigh_check [x] rfl

/-! ## Negative controls -/

/-- The wavelength in nm used where µm is meant: no conversion. -/
def missingConversion : Model :=
  { params := [("wavelength_nm", Units.nm)]
    decls := []
    result := .div (.lit 124062 8 Units.um4PerKm) (pow4 (.var "wavelength_nm"))
    resultUnit := Units.perKm }

/-- The checker rejects it: the result has the dimension of `1/km` and another scale. And the
rejection matters: on 1000 nm its erased program returns `0.00124062 / 1000⁴ = 124062 / 10²⁰`,
which is not the magnitude in `1/km` of the quantity the model denotes. -/
theorem missingConversion_rejected :
    missingConversion.check = .error .unitMismatch ∧
      missingConversion.toIr.evalWith exactOps [Sum.inr 1000] =
        some (Q.ofNat 124062 / Q.ofNat (10 ^ 20)) ∧
      missingConversion.toIr.evalWith exactOps [Sum.inr 1000] ≠
        (missingConversion.den MUnit.scale [1000]).map (· / Units.perKm.scale) := by decide

/-- The conversion from nm to µm written with the factor `1 / 100`. -/
def wrongFactor : Model :=
  { rayleigh with decls := [("lambda_um", .conv (.var "wavelength_nm") Units.um 1 100)] }

theorem wrongFactor_rejected : wrongFactor.check = .error .wrongFactor := by decide

/-- A length in µm plus a length in nm, with no conversion. -/
def addUmNm : Model :=
  { params := [("a", Units.um), ("b", Units.nm)], decls := [],
    result := .add (.var "a") (.var "b"), resultUnit := Units.um }

/-- The checker rejects it: one dimension, two scales. And the rejection matters: on (1, 1) its
erased program returns 2, which is the magnitude of the denoted quantity (1.001 µm) neither in
µm nor in nm. -/
theorem addUmNm_rejected :
    addUmNm.check = .error .unitMismatch ∧
      addUmNm.toIr.evalWith exactOps [Sum.inr 1, Sum.inr 1] = some 2 ∧
      addUmNm.toIr.evalWith exactOps [Sum.inr 1, Sum.inr 1] ≠
        (addUmNm.den MUnit.scale [1, 1]).map (· / Units.um.scale) ∧
      addUmNm.toIr.evalWith exactOps [Sum.inr 1, Sum.inr 1] ≠
        (addUmNm.den MUnit.scale [1, 1]).map (· / Units.nm.scale) := by decide

/-- The same sum with the conversion written. -/
def addUmNmConverted : Model :=
  { addUmNm with result := .add (.var "a") (.conv (.var "b") Units.um 1 1000) }

theorem addUmNmConverted_check : addUmNmConverted.check = .ok Units.um := by decide

/-- A time converted to a length. -/
def convAcrossDims : Model :=
  { params := [("t", Units.s)], decls := [],
    result := .conv (.var "t") Units.um 1 1, resultUnit := Units.um }

theorem convAcrossDims_rejected :
    convAcrossDims.check = .error (.dimMismatch Dim.T Dim.L) := by decide

end Dimensioned
