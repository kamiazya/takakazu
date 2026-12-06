import Dimensioned
import Evidentc

/-!
Generator of the dimensioned-quantities experiment. A model with units (`Dimensioned.Model`)
goes through the unit checker first (`Model.check`); a rejected model is reported with the
checker's reason and nothing is emitted. An accepted model is erased to an `f32` program of the
shared IR (`Model.toIr`), which has no units, rewritten by the exact rewrite of the shared
library and lowered by the shared checked lowerings to the Rust and WGSL ASTs, whose printers
write the code. The units do not reach the code; they are written from the checker's result to
the member `units` of the manifest and to the comment at the head of each emitted file.

`vectors` prints one line `IN OUT` per input: the bit pattern of a binary32 wavelength and the
bit pattern of the value of the lowered program in the IR's binary32 semantics
(`Ir.F32Program.eval`, round-to-nearest-even, compiled).

Usage: `lake exe generate (rust [MODEL] | wesl [MODEL] | vectors | manifest | cost | check SPEC)`,
MODEL one of `rayleigh` (the default), `missing-conversion`, `wrong-factor`, `add-um-nm`,
`conv-across-dims`, `add-length-time`.
-/

open Dimensioned Evidentc

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @Dim.mul_assoc
example := @Dim.mul_comm
example := @Dim.one_mul
example := @Dim.mul_one
example := @Dim.inv_mul_cancel
example := @Dim.mul_inv_cancel
example := @Dim.div_eq_mul_inv
example := @Q.add_assoc
example := @Q.add_comm
example := @Q.add_zero
example := @Q.add_neg_cancel
example := @Q.mul_assoc
example := @Q.mul_comm
example := @Q.mul_one
example := @Q.add_mul
example := @Q.mul_inv_cancel
example := @Q.mul_inv
example := @Q.inv_inv
example := @Q.zpow_add
example := @Q.zpow_neg
example := @Q.zpow_ne_zero
example := @Quantity.mag_of
example := @Quantity.of_mag
example := @Quantity.mag_add
example := @Quantity.mag_sub
example := @Quantity.mag_mul
example := @Quantity.mag_div
example := @mag_of_eq_convert
example := @convert_self
example := @convert_trans
example := @convert_convert
example := @convert_add
example := @convert_int
example := @convRound_err
example := @convRound_spec
example := @convRound_exact
example := @round_trip_loses
example := @convU32_floor
example := @convU32_overflow
example := @FixedPoint.divRound_err
example := @FixedPoint.divRound_exact
example := @sameUnit_ok
example := @sameUnit_self
example := @sameUnit_dimMismatch
example := @sameUnit_unitMismatch
example := @check_add_iff
example := @check_sub_iff
example := @check_add_dimMismatch
example := @check_add_unitMismatch
example := @conv_ok
example := @conv_check
example := @conv_wrongFactor
example := @Expr.den_gauge
example := @Model.den_gauge
example := @mismatch_rejected
example := @mismatch_depends_on_base
example := @Expr.erase_arith
example := @Expr.erase_sound
example := @Model.erase_sound
example := @Model.erase_sound_mag
example := @Model.rust_sound
example := @Model.wgsl_sound
example := @Evidentc.Ir.F32Program.rewrite_toRust?_eval
example := @Evidentc.Ir.F32Program.rewrite_toWgsl?_eval
example := @rayleigh_check
example := @rayleigh_ctx
example := @rayleigh_toIr
example := @rayleigh_den
example := @rayleighIr_checked
example := @rayleighIr_toRust?
example := @rayleighIr_toWgsl?
example := @rayleighRust_sound
example := @rayleighWgsl_sound
example := @missingConversion_rejected
example := @wrongFactor_rejected
example := @addUmNm_rejected
example := @addUmNmConverted_check
example := @convAcrossDims_rejected
example := @Point.vadd_vsub
example := @Point.vsub_vadd
example := @Point.vadd_vadd
example := @Point.vsub_self
example := @AffineUnit.reading_point
example := @AffineUnit.point_reading
example := @AffineUnit.convert_self
example := @AffineUnit.convert_trans
example := @AffineUnit.convert_convert
example := @AffineUnit.reading_vsub
example := @AffineUnit.convert_sub
example := @AffineUnit.point_vadd
example := @celsius_instances
example := @difference_is_not_a_reading
example := @convert_not_additive

/-! ## The units, as text -/

/-- The units that have a name in the manifest. -/
def namedUnits : List (String × MUnit) :=
  [("nm", Units.nm), ("um", Units.um), ("m", Units.m), ("km", Units.km), ("s", Units.s),
    ("1/km", Units.perKm), ("um^4/km", Units.um4PerKm)]

/-- The name of a unit in `namedUnits`, by equality of units (dimension and exact scale). -/
def unitName (u : MUnit) : String :=
  match namedUnits.find? (fun p => p.2 = u) with
  | some p => p.1
  | none => "unnamed"

/-- The scale as a power of ten, searched by exact equality among `10^-40`, …, `10^40`. -/
def scaleText (u : MUnit) : String :=
  match (List.range 81).find? (fun (i : Nat) => u.scale = Q.zpow 10 (by decide) ((i : Int) - 40)) with
  | some i => s!"10^{(i : Int) - 40}"
  | none => "not a power of ten from 10^-40 to 10^40"

/-- The non-zero exponents of a dimension. -/
def dimJson (d : Dim) : String :=
  Json.inlineObject
    ([("length", d.length), ("mass", d.mass), ("time", d.time), ("current", d.current),
        ("temperature", d.temperature), ("amount", d.amount), ("luminous", d.luminous)].filterMap
      fun (n, e) => if e = 0 then none else some (n, toString e))

def unitJson (u : MUnit) : List (String × String) :=
  [("unit", Json.str (unitName u)), ("dimension", dimJson u.dim), ("scale", Json.str (scaleText u))]

def namedUnitJson (name : String) (u : MUnit) : String :=
  Json.inlineObject (("name", Json.str name) :: unitJson u)

/-! ## Emission, through the checker -/

/-- The checker's reason, as text. -/
def Dimensioned.TypeError.text : TypeError → String
  | .unbound n => s!"unbound name {n}"
  | .dimMismatch f e => s!"dimension mismatch: found {dimJson f}, expected {dimJson e}"
  | .unitMismatch => "unit mismatch: one dimension, different scales (a conversion is missing)"
  | .wrongFactor => "wrong factor: the factor of a conversion is not the ratio of the scales"
  | .zeroFactor => "zero factor: a conversion factor with p = 0 or q = 0"
  | .duplicateParam => "duplicate parameter name"

/-- What the generator emits for an accepted model. -/
structure Emitted where
  rust : Rust.F32FnDef
  wgsl : Wgsl.F32FnDef
  log : Ir.Log
  /-- The units the checker found: declarations (innermost first), then parameters. -/
  ctx : Ctx
  /-- The unit of the result. -/
  unit : MUnit

/-- The code of a model, if the unit checker accepts it. -/
def emit (name : String) (m : Model) : Except String Emitted := do
  let unit ← match m.check with
    | .ok u => pure u
    | .error e => throw s!"rejected by the unit checker: {e.text}"
  let ctx ← match m.ctx with
    | .ok c => pure c
    | .error e => throw s!"rejected by the unit checker: {e.text}"
  let (p, log) := m.toIr.rewrite
  let rust ← match p.toRust? name with
    | .ok f => pure f
    | .error _ => throw "the erased program cannot be lowered to Rust"
  let wgsl ← match p.toWgsl? name with
    | .ok f => pure f
    | .error _ => throw "the erased program cannot be lowered to WGSL"
  pure { rust, wgsl, log, ctx, unit }

/-- The models the generator knows, by name. -/
def models : List (String × String × Model) :=
  [("rayleigh", "rayleigh", rayleigh),
    ("missing-conversion", "missing_conversion", missingConversion),
    ("wrong-factor", "wrong_factor", wrongFactor),
    ("add-um-nm", "add_um_nm", addUmNm),
    ("conv-across-dims", "conv_across_dims", convAcrossDims),
    ("add-length-time", "add_length_time", mismatch)]

/-- The units of the parameters, of the declarations (in order) and of the result. -/
def unitLines (m : Model) (e : Emitted) : List (String × MUnit) × List (String × MUnit) × MUnit :=
  let decls := (e.ctx.take m.decls.length).reverse
  (m.params, decls, e.unit)

/-- The member `units` of the manifest, at nesting depth `depth`. -/
def unitsMember (depth : Nat) (m : Model) (e : Emitted) : String :=
  let (ps, ds, r) := unitLines m e
  Json.objectLines depth [
    ("note", Json.str "the units that the unit checker found (Dimensioned.Model.check); they are erased from the code. dimension: the non-zero exponents of the base dimensions; scale: the size of the unit in the coherent unit of its dimension"),
    ("params", "[" ++ ", ".intercalate (ps.map fun (n, u) => namedUnitJson n u) ++ "]"),
    ("decls", "[" ++ ", ".intercalate (ds.map fun (n, u) => namedUnitJson n u) ++ "]"),
    ("result", Json.inlineObject (unitJson r))]

/-- The comment at the head of an emitted file: `lead` starts each line. -/
def header (lead : String) (m : Model) (e : Emitted) : String :=
  let (ps, ds, r) := unitLines m e
  let line (kind n : String) (u : MUnit) : String :=
    s!"{lead}   {kind} {n}: {unitName u} (dimension {dimJson u.dim}, scale {scaleText u})\n"
  s!"{lead} Generated by takakazu; do not edit.\n" ++
  s!"{lead}\n" ++
  s!"{lead} The model is written with units, which the unit checker accepted and which are erased\n" ++
  s!"{lead} from this code: every value below is a bare f32 magnitude in the unit listed here.\n" ++
  String.join (ps.map fun (n, u) => line "parameter" n u) ++
  String.join (ds.map fun (n, u) => line "declaration" n u) ++
  s!"{lead}   result: {unitName r} (dimension {dimJson r.dim}, scale {scaleText r})\n" ++
  s!"{lead} Names introduced by the rewrite of the shared library (cse_*) have no unit listed.\n" ++
  s!"{lead} Lean theorems Dimensioned.Model.rust_sound and Dimensioned.Model.wgsl_sound: over exact\n" ++
  s!"{lead} rational arithmetic the function returns the magnitude, in the unit of the result, of\n" ++
  s!"{lead} the quantity the model denotes. The f32 rounding error is not proven.\n\n"

/-! ## Test vectors -/

/-- The pseudo-random sequence that spreads the test inputs (xorshift32). -/
def xorshift (s : BitVec 32) : BitVec 32 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 17)
  s ^^^ (s <<< 5)

/-- `n` pseudo-random wavelengths `k / 1000` nm with `k` in `[1000, 10^9]`, so from 1 nm to
10^6 nm, each the binary32 value nearest to the decimal. -/
def randomInputs : Nat → BitVec 32 → List (BitVec 32)
  | 0, _ => []
  | n + 1, s =>
    let r := xorshift s
    Binary32.ofDecimal (r.toNat % 999999001 + 1000) 3 :: randomInputs n r

/-- The number of whole wavelengths at the start of `vectorInputs`. -/
def wholeCount : Nat := 2000

/-- The inputs of `generate vectors`: the whole wavelengths 1, 2, …, 2000 nm, then 2000
pseudo-random wavelengths from 1 nm to 10^6 nm. -/
def vectorInputs : List (BitVec 32) :=
  (List.range wholeCount).map (fun i => Binary32.ofDecimal (i + 1) 0) ++
    randomInputs 2000 0x2545F491

/-! ## Claims -/

/-- The claims `generator_refuses_rejected_models_rust` and
`generator_refuses_rejected_models_wesl`: one check runs `generate rust` and `generate wesl` on the
same models, so the claim of each target has the same text. -/
def generatorRefuses (id : String) : Claim :=
  ⟨id, .tested, "check.sh: `generate rust MODEL` and `generate wesl MODEL` for the rejected models missing-conversion, wrong-factor, add-um-nm, conv-across-dims and add-length-time",
    "for each of the 5 rejected models the generator exits with code 1, prints the checker's reason and writes no code, for Rust and for WESL; for the accepted model it writes the code"⟩

/-- The claims `metadata_retained_rust` and `metadata_retained_wesl`: one check reads the manifest
and the comments of both emitted files, so the claim of each target has the same text. -/
def metadataRetained (id : String) : Claim :=
  ⟨id, .tested, "check.sh: the member units of `generate manifest` and the comments of `generate rust` and `generate wesl`, compared with the expected units",
    "the units that the checker found are written to the manifest (member units: for the parameter wavelength_nm the unit nm, dimension length^1, scale 10^-9; for the declaration lambda_um the unit um, scale 10^-6; for the result the unit 1/km, dimension length^-1, scale 10^-3) and to the comment at the head of each emitted file, and the emitted functions contain no unit. A check of the generator's output for the one accepted model, not a theorem about the generator"⟩

def claims : List Claim := [
  ⟨"dimension_group", .proven, "Dimensioned.Dim.mul_assoc, Dimensioned.Dim.mul_comm, Dimensioned.Dim.one_mul, Dimensioned.Dim.mul_one, Dimensioned.Dim.inv_mul_cancel, Dimensioned.Dim.mul_inv_cancel, Dimensioned.Dim.div_eq_mul_inv",
    "a dimension is a vector of seven integer exponents (length, mass, time, electric current, thermodynamic temperature, amount of substance, luminous intensity); under the product, which adds exponents, dimensions are an abelian group, and the quotient is the product with the inverse"⟩,
  ⟨"exact_rational_scalar", .proven, "Dimensioned.Q.add_assoc, Dimensioned.Q.add_comm, Dimensioned.Q.add_zero, Dimensioned.Q.add_neg_cancel, Dimensioned.Q.mul_assoc, Dimensioned.Q.mul_comm, Dimensioned.Q.mul_one, Dimensioned.Q.add_mul, Dimensioned.Q.mul_inv_cancel, Dimensioned.Q.mul_inv, Dimensioned.Q.inv_inv, Dimensioned.Q.zpow_add, Dimensioned.Q.zpow_neg, Dimensioned.Q.zpow_ne_zero",
    "magnitudes and scales are rational numbers Q, defined in this experiment as fractions of integers with a non-zero denominator up to cross-multiplication (Lean core v4.19.0 has no rational type with lemmas): + and * are associative and commutative with units 0 and 1, x + -x = 0, * distributes over +, x * x⁻¹ = 1 for x ≠ 0, (x * y)⁻¹ = x⁻¹ * y⁻¹, x⁻¹⁻¹ = x, and the integer powers of a positive natural p satisfy p^(a+b) = p^a * p^b, p^(-a) = (p^a)⁻¹ and p^a ≠ 0. The inverse is total with 0⁻¹ = 0. There is no order on Q"⟩,
  ⟨"quantity_operations", .proven, "Dimensioned.Quantity.mag_of, Dimensioned.Quantity.of_mag, Dimensioned.Quantity.mag_add, Dimensioned.Quantity.mag_sub, Dimensioned.Quantity.mag_mul, Dimensioned.Quantity.mag_div",
    "Quantity d is a quantity of dimension d, the dimension an index of the type, stored as its magnitude in the coherent unit; a unit is a dimension and a non-zero rational scale. The magnitude in u of x units u is x, and a quantity is its magnitude in u units u; the magnitude of a sum or a difference of two quantities of one dimension, in a unit of that dimension, is the sum or the difference of the magnitudes; the magnitude of a product or a quotient, in the product or the quotient of two units, is the product or the quotient of the magnitudes"⟩,
  ⟨"incompatible_addition_rejected_by_types", .tested, "check.sh: lake env lean (Lean 4.19.0) on negative/AddDimensions.lean, which adds two lengths and then a length and a time",
    "the elaborator accepts the sum of two Quantity values of one dimension and rejects the sum of a length and a time: exactly 1 error in the file, a failure to synthesize HAdd at the second sum. An observation of the elaborator on one file, not a theorem: + on Quantity exists only as Add (Quantity d). Dimensions that are provably equal and not definitionally equal (d₁ * d₂ and d₂ * d₁ for variables) are rejected too, and need a cast"⟩,
  ⟨"scale_conversion_exact", .proven, "Dimensioned.mag_of_eq_convert, Dimensioned.convert_self, Dimensioned.convert_trans, Dimensioned.convert_convert, Dimensioned.convert_add",
    "convert u v x = x * scale(u) / scale(v), on rationals, is the magnitude in v of x units u (for v of the dimension of u); it is the identity for v = u, conversions compose (u to v to w is u to w), converting there and back returns x, and conversion distributes over sums. Nothing is rounded. convert itself does not require u and v to have one dimension: the identities hold for every pair of units, and only mag_of_eq_convert gives the result a meaning"⟩,
  ⟨"rounded_conversion_error", .proven, "Dimensioned.convert_int, Dimensioned.convRound_err, Dimensioned.convRound_spec, Dimensioned.convRound_exact, Dimensioned.round_trip_loses, from FixedPoint.divRound_err and FixedPoint.divRound_exact (experiments/fixed-point)",
    "integer magnitudes (a count of units, unbounded): for units u, v whose ratio of scales is p / q with naturals p and q > 0 (scale(u) * q = scale(v) * p), the exact conversion of the integer n is the rational n * p / q, and convRound mode n p q (the quotient rounded by FixedPoint.divRound: floor, toward zero or nearest-even) plus r / q equals it for an integer r with 2 * |r| ≤ h * q, h = 1 for nearest-even and 2 for floor and toward zero: an error of at most half a unit of v, or at most one unit; no error when q divides n * p. Rounding is not invertible: 1499 nm to the nearest µm and back is 1000 nm. Nothing here is about binary32"⟩,
  ⟨"word_conversion_scope", .proven, "Dimensioned.convU32_floor, Dimensioned.convU32_overflow",
    "the scope of the integer conversion in 32-bit words: for naturals n, p, q with 0 < q < 2^32 and n * p < 2^32, the u32 computation (n * p) / q (wrapping product, unsigned division) is the floor conversion convRound floor n p q; outside that scope it is not: 5000000 µm to nm (p = 1000, q = 1) wraps to another value"⟩,
  ⟨"checker_rejects_mismatch", .proven, "Dimensioned.check_add_iff, Dimensioned.check_sub_iff, Dimensioned.check_add_dimMismatch, Dimensioned.check_add_unitMismatch, Dimensioned.conv_ok, Dimensioned.conv_check, Dimensioned.conv_wrongFactor, Dimensioned.sameUnit_ok, Dimensioned.sameUnit_self, Dimensioned.sameUnit_dimMismatch, Dimensioned.sameUnit_unitMismatch",
    "the checker of expressions with units (Expr.check): a sum, and a difference, is accepted with the unit u exactly when both operands are accepted with u; a sum of accepted operands of different dimensions is rejected as a dimension mismatch, and of one dimension and different scales as a unit mismatch (no conversion is inserted); a conversion conv a u p q is accepted, with the unit u, exactly when a is accepted with a unit of the dimension of u, p and q are non-zero, and p / q is the ratio of the scales (scale(a) * q = scale(u) * p), and with non-zero p and q of another ratio it is rejected as a wrong factor"⟩,
  ⟨"denotation_independent_of_base_units", .proven, "Dimensioned.Model.den_gauge, Dimensioned.Expr.den_gauge, Dimensioned.mismatch_rejected, Dimensioned.mismatch_depends_on_base",
    "what the dimension check buys: for every change of the base units, a factor G d for each dimension d with G (a * b) = G a * G b and G a⁻¹ = (G a)⁻¹ (Dimensioned.Gauge), a model that the checker accepts with the unit u denotes, under the changed base, G (dim u) times what it denotes under the original one, on every list of input magnitudes (both undefined together). A model that adds a length in metres to a time in seconds, which the checker rejects as a dimension mismatch, does not: on (1, 1) it denotes 2 under metre and second and 1001 under millimetre and second, neither 1000 times 2 nor 1 times 2"⟩,
  ⟨"erasure_sound_rust", .proven, "Dimensioned.Model.erase_sound, Dimensioned.Model.erase_sound_mag, Dimensioned.Expr.erase_sound, Dimensioned.Expr.erase_arith, Dimensioned.Model.rust_sound, from Evidentc.Ir.F32Program.rewrite_toRust?_eval",
    "Model.toIr erases a model to an f32 program of the shared IR, which has no units: variables and the digits of literals are kept, and a conversion by p / q becomes a division by q when p = 1 (a division by 1 remains when q = 1 too), a multiplication by p when q = 1 and p ≠ 1, and otherwise a multiplication by p followed by a division by q. If the checker accepts the model with the unit u, then on every list of input magnitudes, one per parameter, the model denotes a quantity v and the erased program, evaluated over exact rational arithmetic (Dimensioned.exactOps: the IR's binary32 interface instantiated with Q, literals as their decimal values, nothing rounded, x / 0 = 0), returns v / scale(u), which is Quantity.mag in u of the typed quantity of dimension dim u with the coherent magnitude v (erase_sound_mag); so does the Rust function that the shared checked lowering produces from the erased program after the exact rewrite of the shared library. The erased expressions use variables, literals, +, -, * and / only. Exact arithmetic is not binary32: see f32_numeric_error"⟩,
  ⟨"erasure_sound_wesl", .proven, "Dimensioned.Model.erase_sound, Dimensioned.Model.erase_sound_mag, Dimensioned.Expr.erase_sound, Dimensioned.Expr.erase_arith, Dimensioned.Model.wgsl_sound, from Evidentc.Ir.F32Program.rewrite_toWgsl?_eval",
    "Model.toIr erases a model to an f32 program of the shared IR, which has no units: variables and the digits of literals are kept, and a conversion by p / q becomes a division by q when p = 1 (a division by 1 remains when q = 1 too), a multiplication by p when q = 1 and p ≠ 1, and otherwise a multiplication by p followed by a division by q. If the checker accepts the model with the unit u, then on every list of input magnitudes, one per parameter, the model denotes a quantity v and the erased program, evaluated over exact rational arithmetic (Dimensioned.exactOps: the IR's binary32 interface instantiated with Q, literals as their decimal values, nothing rounded, x / 0 = 0), returns v / scale(u), which is Quantity.mag in u of the typed quantity of dimension dim u with the coherent magnitude v (erase_sound_mag); so does the WGSL function that the shared checked lowering produces from the erased program after the exact rewrite of the shared library. The erased expressions use variables, literals, +, -, * and / only. Exact arithmetic is not binary32: see f32_numeric_error"⟩,
  ⟨"candidate_rayleigh_rust", .proven, "Dimensioned.rayleigh_check, Dimensioned.rayleigh_ctx, Dimensioned.rayleigh_toIr, Dimensioned.rayleigh_den, Dimensioned.rayleighIr_checked, Dimensioned.rayleighIr_toRust?, Dimensioned.rayleighRust_sound",
    "the computation of experiments/derive-rayleigh written with units: the parameter wavelength_nm in nm, the declaration lambda_um, its conversion to µm by the written factor 1 / 1000, the literal 0.00124062 in µm^4/km, and the result k / ((lambda_um * lambda_um) * (lambda_um * lambda_um)) declared in 1/km. The checker accepts it with the unit 1/km and finds µm for lambda_um; it denotes k / λ^4 with λ the wavelength; its erasure is the f32 program lambda_um = wavelength_nm / 1000, result 0.00124062 / ((lambda_um * lambda_um) * (lambda_um * lambda_um)); the rewritten program passes Ir.F32Program.checked, and the emitted Rust function rayleigh is its checked lowering and returns, over exact rational arithmetic, the magnitude in 1/km of the denoted quantity on every wavelength magnitude. That this is the code that experiments/derive-rayleigh emits is not proven"⟩,
  ⟨"candidate_rayleigh_wesl", .proven, "Dimensioned.rayleigh_check, Dimensioned.rayleigh_ctx, Dimensioned.rayleigh_toIr, Dimensioned.rayleigh_den, Dimensioned.rayleighIr_checked, Dimensioned.rayleighIr_toWgsl?, Dimensioned.rayleighWgsl_sound",
    "the computation of experiments/derive-rayleigh written with units: the parameter wavelength_nm in nm, the declaration lambda_um, its conversion to µm by the written factor 1 / 1000, the literal 0.00124062 in µm^4/km, and the result k / ((lambda_um * lambda_um) * (lambda_um * lambda_um)) declared in 1/km. The checker accepts it with the unit 1/km and finds µm for lambda_um; it denotes k / λ^4 with λ the wavelength; its erasure is the f32 program lambda_um = wavelength_nm / 1000, result 0.00124062 / ((lambda_um * lambda_um) * (lambda_um * lambda_um)); the rewritten program passes Ir.F32Program.checked, and the emitted WGSL function rayleigh is its checked lowering and returns, over exact rational arithmetic, the magnitude in 1/km of the denoted quantity on every wavelength magnitude. That this is the code that experiments/derive-rayleigh emits is not proven"⟩,
  ⟨"negative_controls", .proven, "Dimensioned.missingConversion_rejected, Dimensioned.wrongFactor_rejected, Dimensioned.addUmNm_rejected, Dimensioned.addUmNmConverted_check, Dimensioned.convAcrossDims_rejected, Dimensioned.mismatch_rejected (decide)",
    "decided by the kernel on concrete models: the candidate with the wavelength in nm used where µm is meant is rejected as a unit mismatch at the result, and on 1000 nm its erased program does not return the magnitude in 1/km of the denoted quantity; with the conversion factor 1 / 100 it is rejected as a wrong factor; a length in µm plus a length in nm is rejected as a unit mismatch, and on (1, 1) its erased program returns 2, the magnitude of the denoted quantity neither in µm nor in nm, while the same sum with the conversion written is accepted; a time converted to a length, and a length plus a time, are rejected as dimension mismatches"⟩,
  generatorRefuses "generator_refuses_rejected_models_rust",
  generatorRefuses "generator_refuses_rejected_models_wesl",
  metadataRetained "metadata_retained_rust",
  metadataRetained "metadata_retained_wesl",
  ⟨"affine_units", .proven, "Dimensioned.Point.vadd_vsub, Dimensioned.Point.vsub_vadd, Dimensioned.Point.vadd_vadd, Dimensioned.Point.vsub_self, Dimensioned.AffineUnit.reading_point, Dimensioned.AffineUnit.point_reading, Dimensioned.AffineUnit.convert_self, Dimensioned.AffineUnit.convert_trans, Dimensioned.AffineUnit.convert_convert, Dimensioned.AffineUnit.reading_vsub, Dimensioned.AffineUnit.convert_sub, Dimensioned.AffineUnit.point_vadd, Dimensioned.celsius_instances, Dimensioned.difference_is_not_a_reading, Dimensioned.convert_not_additive",
    "units with an origin, kept apart from linear units: Point d is a point of a scale (a temperature reading), Quantity d a difference; point - point is a quantity and point + quantity a point, with the torsor laws; an affine unit is a scale and an origin, a reading and its point are inverse, the conversion of readings (x * scale(u) + origin(u) - origin(v)) / scale(v) is the identity for v = u, composes and inverts, the difference of two readings converts by the scales alone (the linear conversion of the difference), and moving a reading by a difference adds the magnitudes. Instances: 0 °C is 273.15 K and 32 °F, 100 °C is 212 °F, -40 °C is -40 °F; a difference of 10 °C is 10 K and 18 °F, which converting it as a reading does not give; the affine conversion is not additive. Affine units are not part of the expression checker or of the erasure"⟩,
  ⟨"point_addition_rejected_by_types", .tested, "check.sh: lake env lean (Lean 4.19.0) on negative/AddPoints.lean, which subtracts two points and then adds them",
    "the elaborator accepts the difference of two Point values and rejects their sum: exactly 1 error in the file, a failure to synthesize HAdd at the sum. An observation of the elaborator on one file, not a theorem: Point has no Add instance"⟩,
  ⟨"f32_numeric_error", .unknown, "none: the soundness of the erasure is stated over exact rational arithmetic",
    "how far the binary32 result of the emitted code is from the exact magnitude: not proven and not measured here, for the candidate or in general; overflow, underflow, division by zero (exact arithmetic gives x / 0 = 0, binary32 an infinity or a NaN) and conversion factors that are not binary32 values are part of it. experiments/derive-rayleigh proves an error bound for the code it emits for the same formula; that bound is not carried over, since the two programs are not proven equal"⟩,
  ⟨"rust_semantics_faithful", .assumed, "Rust reference (f32 is IEEE 754 binary32; rustc neither reassociates nor contracts f32 operations without fast-math flags, not proven here)",
    "Evidentc.Rust.F32FnDef.evalF32 over Evidentc.Binary32.rne agrees with rustc on the emitted subset: an f32 parameter, let bindings of f32 expressions, decimal literals, and * and / as binary32 operations with round to nearest, ties to even, evaluated as written, up to the bits of NaN results: a NaN result is any NaN, its sign and payload unspecified and not necessarily a function of the operands (Evidentc.Binary32, section NaN results), so results are compared with bit equality up to NaN (scripts/f32_results.rs). Under it, the compiled function computes the erased IR program evaluated over Evidentc.Binary32.rne (Evidentc.Ir.F32Program.rewrite_toRust?_eval holds over every binary32 interface), and cpu_matches_vectors tests it on finitely many inputs. Dimensioned.Model.rust_sound does not carry over: it is stated over exact rational arithmetic (Dimensioned.exactOps), and how far the binary32 result is from it is f32_numeric_error"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "WGSL specification, W3C Candidate Recommendation Draft, 28 November 2026, as cited and read in Evidentc.Wgsl (§ 3.5.2, § 15.7.2, § 15.7.4, § 15.7.4.1, § 15.7.5); not proven here",
    "Evidentc.Wgsl.F32FnDef.evalF32 over Evidentc.Binary32.rne agrees with WGSL implementations on the emitted subset, the same as the Rust one: an f32 parameter, let bindings of f32 expressions, decimal literals, and * and / evaluated as written. This assumes more than WGSL guarantees, as Evidentc.Wgsl lists: WGSL fixes no rounding mode: a correctly rounded operation may round up or down (§ 15.7.2, § 15.7.4), and nothing requires each occurrence to choose the same way, so no single binary32 interface need describe an implementation; / is accurate to 2.5 ULP for |y| in [2^-126, 2^126] and undefined outside it, not correctly rounded (§ 15.7.4.1); a literal is rounded twice, through AbstractFloat (§ 3.5.2); an implementation may reorder and fuse operations (§ 15.7.5), may flush subnormals to zero and ignore the sign of a zero (§ 15.7.2), and may treat an overflow, an infinity or a NaN as an indeterminate value (Finite Math Assumption, § 15.7.2). The assumption is that an implementation does none of these on the emitted function, so its results are the round-to-nearest-even ones, a NaN result being any NaN, its sign and payload unspecified (Evidentc.Binary32, section NaN results). Under it, the emitted WGSL computes the erased IR program evaluated over Evidentc.Binary32.rne (Evidentc.Ir.F32Program.rewrite_toWgsl?_eval holds over every binary32 interface). Dimensioned.Model.wgsl_sound does not carry over: it is stated over exact rational arithmetic (Dimensioned.exactOps); see f32_numeric_error. The WGSL is not run here, on a GPU or otherwise: naga only validates it (wesl_output_validates), and gpu_values is unknown"⟩,
  ⟨"printers_faithful_rust", .assumed, "none: the printer of the Rust AST is not proven to print text that parses back to the same AST",
    "the printed Rust functions are the ASTs that the proofs are about; check.sh only checks that rustc accepts the printed file, and vectors_cpu.rs tests the compiled Rust"⟩,
  ⟨"printers_faithful_wesl", .assumed, "none: the printer of the WGSL AST is not proven to print text that parses back to the same AST",
    "the printed WGSL functions are the ASTs that the proofs are about; check.sh only checks that naga accepts the printed file"⟩,
  ⟨"rust_output_parses", .tested, "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust`",
    "the emitted Rust file parses and type-checks without warnings on the rustc used"⟩,
  ⟨"wesl_output_validates", .tested, "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate wesl`",
    "the emitted WESL uses no WESL-only syntax and parses and validates as a WGSL module with the naga version used. Says nothing about the values computed on a GPU"⟩,
  ⟨"cpu_matches_vectors", .tested, "vectors_cpu.rs against `generate vectors`, run by check.sh: rustc -O with rustc 1.97.1 on x86_64 Linux",
    s!"the compiled Rust rayleigh agrees with the lowered program in the IR's binary32 semantics (Evidentc.Ir.F32Program.eval, round-to-nearest-even, evaluated by compiled Lean) on the {vectorInputs.length} input vectors of `generate vectors`: the {wholeCount} whole wavelengths 1, 2, ..., {wholeCount} nm and {vectorInputs.length - wholeCount} pseudo-random wavelengths k / 1000 nm from 1 nm to 10^6 nm, 0 mismatches under bit equality up to NaN (scripts/f32_results.rs, the relation that experiments/target-capabilities calls Relation.upToNaN: the same bits, the sign of zero included, on results that are not NaN, and a NaN for a NaN whatever its bits; of the {vectorInputs.length} results compared, 0 were NaN on both sides, 0 of them with different bits, so this is plain bit equality on these inputs). A test of the code against the IR's binary32 semantics on these inputs; it says nothing about units, other inputs or other platforms"⟩,
  ⟨"cpu_mutants", .tested, "check.sh: mutated copies of the emitted Rust (the conversion factor 1000 changed to 100, the division of the conversion changed to a multiplication, and the constant 0.00124062 changed to 0.00124063), compiled with rustc 1.97.1 on x86_64 Linux",
    "each of the 3 mutated copies makes vectors_cpu.rs fail (exit code 1, mismatches against the vectors)"⟩,
  ⟨"gpu_values", .unknown, "none",
    "the values the WGSL function computes on a GPU are not tested: the emitted WESL is validated, not run"⟩,
  ⟨"not_covered", .unknown, "none",
    "not proven or not attempted: units with an irrational scale (an angle in degrees against radians) and fractional exponents of dimensions; negation and negative literals in expressions; functions that need a dimensionless argument (exp, log, sqrt of a square); affine units in the expression checker and the erasure; integer magnitudes in the emitted code (convRound and the u32 conversion are models, not emitted); a parser or a surface syntax for models with units; inference of a missing conversion (the checker rejects, it does not insert); and a declaration that reuses the name of a parameter or of an earlier declaration, which the checker accepts as shadowing while the lowering of the shared library refuses the program"⟩
]

-- Every claim id is used once.
#guard claimsWellFormed claims []

/-- The static cost of the emitted functions (`Evidentc.Cost`), as the manifest member `cost` at
`depth`. -/
def costMember (depth : Nat) (e : Emitted) : String :=
  Cost.manifestMember depth [Cost.ofRustF32 e.rust] [Cost.ofWgslF32 e.wgsl]

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "dimension_group" | "exact_rational_scalar" | "quantity_operations"
  | "incompatible_addition_rejected_by_types" | "scale_conversion_exact"
  | "rounded_conversion_error" | "word_conversion_scope" | "checker_rejects_mismatch"
  | "denotation_independent_of_base_units" | "negative_controls" | "affine_units"
  | "point_addition_rejected_by_types" => some (.shared, .model)
  | "f32_numeric_error" => some (.shared, .lowering)
  | "erasure_sound_rust" | "candidate_rayleigh_rust" => some (.rust, .lowering)
  | "erasure_sound_wesl" | "candidate_rayleigh_wesl" => some (.wesl, .lowering)
  | "generator_refuses_rejected_models_rust" | "metadata_retained_rust" => some (.rust, .printing)
  | "generator_refuses_rejected_models_wesl" | "metadata_retained_wesl" => some (.wesl, .printing)
  | _ => none

#guard Report.allPlaced places claims

def manifest (e : Emitted) : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "Rayleigh scattering at sea level, beta = k / lambda^4, written with units: wavelength in nm, lambda in um, k = 0.00124062 um^4/km, beta in 1/km"),
    ("units", unitsMember 1 rayleigh e),
    ("cost", costMember 1 e),
    ("rewrites", Ir.F32Program.rewritesMember 1 [("rayleigh", e.log)]),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def bits (x : BitVec 32) : String := toString x.toNat

/-- Emit the code of the model named `model` for a target, or report why it is rejected. -/
def emitNamed (model : String) (print : Model → Emitted → String) : IO UInt32 := do
  match models.find? (·.1 == model) with
  | none => IO.eprintln s!"unknown model: {model}"; pure 2
  | some (_, fn, m) =>
    match emit fn m with
    | .ok e => IO.print (print m e); pure 0
    | .error msg => IO.eprintln s!"{model}: {msg}"; pure 1

def usage : String :=
  "usage: generate (rust [MODEL] | wesl [MODEL] | vectors | manifest | cost | check SPEC)"

def main (args : List String) : IO UInt32 := do
  let rust (m : Model) (e : Emitted) : String := header "//!" m e ++ e.rust.print ++ "\n"
  let wesl (m : Model) (e : Emitted) : String := header "//" m e ++ e.wgsl.print ++ "\n"
  match args with
  | ["rust"] => emitNamed "rayleigh" rust
  | ["rust", model] => emitNamed model rust
  | ["wesl"] => emitNamed "rayleigh" wesl
  | ["wesl", model] => emitNamed model wesl
  | ["check", spec] => runCheck claims spec
  | [cmd] =>
    let e ← match emit "rayleigh" rayleigh with
      | .ok e => pure e
      | .error msg => throw (IO.userError msg)
    match cmd with
    | "vectors" =>
      for x in vectorInputs do
        match rayleighIr.eval [.inr x] with
        | some y => IO.println s!"{bits x} {bits y}"
        | none => IO.eprintln "the program has no value"; return 1
      pure 0
    | "manifest" => IO.println (← IO.ofExcept (manifest e)); pure 0
    | "cost" => IO.println (costMember 0 e); pure 0
    | _ => IO.eprintln usage; pure 2
  | _ => IO.eprintln usage; pure 2
