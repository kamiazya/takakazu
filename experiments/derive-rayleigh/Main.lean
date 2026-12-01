import DeriveRayleigh
import Evidentc

/-!
Generator. Code is produced by running `solveMul` on the author's relation, then `lower`,
then the checked lowerings `rustFnOf` and `wgslFnOf`, which translate the f32 expression to
an `f32` program of the shared IR and lower it with the shared checked lowerings to the
Rust and WGSL ASTs, whose printers write the code; it is not written from a hand-written formula. The manifest
lists each claim with its status and evidence; `check` reports claims whose status does not
satisfy the request. The claim model, the manifest's JSON and the requirement checker come
from the shared `Evidentc` library.
-/

open DeriveRayleigh Evidentc

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @sky_equiv
example := @sky_equiv_needs_condition
example := @sky_lower_real
example := @solveMul_sound
example := @rustFnOf_evalF32
example := @wgslFnOf_evalF32
example := @sky_ast_exact
example := @sky_ir_eval
example := @Evidentc.Ir.F32Program.toRust?_eval
example := @Evidentc.Ir.F32Program.toWgsl?_eval
example := @Evidentc.Ir.F32Program.toWgsl?_noConstArith

def claims : List Claim := [
  ⟨"real_model_equivalence", .proven, "DeriveRayleigh.sky_equiv",
    "over ℝ, for 0 < λ: β·λ^4 = k ↔ β = k/λ^4"⟩,
  ⟨"side_condition_required", .proven, "DeriveRayleigh.sky_equiv_needs_condition",
    "the equivalence is false without λ^4 ≠ 0 (λ = 0, k = 0, β = 1)"⟩,
  ⟨"lowering_preserves_real_semantics", .proven, "DeriveRayleigh.sky_lower_real",
    "read over ℝ without rounding, the emitted expression equals k/λ^4 with λ = nm/1000, k = 0.00124062"⟩,
  ⟨"ir_denotes_f32_expression_rne", .proven, "DeriveRayleigh.sky_ir_eval",
    "the f32 expression is translated to an f32 program of the shared IR (Evidentc.Ir.F32Program), whose semantics (Evidentc.Ir.F32Program.eval) is IEEE 754 binary32 with round-to-nearest-even on bit patterns (Evidentc.Binary32.rne); on every input bit pattern it returns the f32 expression read in Evidentc.Binary32.rne, one rounding per literal and per operation"⟩,
  ⟨"rust_ast_denotes_f32_expression", .proven, "DeriveRayleigh.rustFnOf_evalF32, Evidentc.Ir.F32Program.toRust?_eval",
    "lowered through the shared IR and its checked Rust lowering, for every binary32 interface ops (Evidentc.Binary32Ops, Evidentc.Binary32.rne included), the Rust AST's f32 semantics returns the f32 expression read over ops, on every input"⟩,
  ⟨"wgsl_ast_denotes_f32_expression", .proven, "DeriveRayleigh.wgslFnOf_evalF32, Evidentc.Ir.F32Program.toWgsl?_eval, Evidentc.Ir.F32Program.toWgsl?_noConstArith",
    "lowered through the shared IR and its checked WGSL lowering, for every binary32 interface ops (Evidentc.Binary32Ops, Evidentc.Binary32.rne included), the WGSL AST's f32 semantics returns the f32 expression read over ops, on every input, and no * or / of it is a const-expression"⟩,
  ⟨"ast_exact_reading_is_derived_formula", .proven, "DeriveRayleigh.sky_ast_exact",
    "read with exact real arithmetic in place of binary32 (literal m/10^e, no rounding), the Rust and WGSL ASTs return k/λ^4 with λ = nm/1000, k = 0.00124062"⟩,
  ⟨"rust_f32_is_ieee_binary32", .assumed, "Rust reference (f32 is IEEE-754 binary32)",
    "Rust f32 *, / and the conversion of decimal literals are IEEE-754 binary32 with round-to-nearest-even, so the Rust AST's ops is that instance (Evidentc.Binary32.rne); NaN payloads are not modelled: Binary32.rne returns the quiet NaN 0x7FC00000, Rust does not fix the bits of a NaN result"⟩,
  ⟨"wgsl_f32_is_ieee_binary32", .unknown, "none: the WGSL specification does not guarantee it, so it is not assumed",
    "WGSL f32 *, / and the conversion of decimal literals are IEEE-754 binary32 with round-to-nearest-even. WGSL fixes no rounding mode, requires only 2.5 ULP for x / y, may flush subnormals to zero, may give an indeterminate value on overflow, infinity or NaN, and converts literals through AbstractFloat"⟩,
  ⟨"f32_literal_rounding", .assumed, "Rust reference",
    "in Rust, the decimal literals 0.00124062 and 1000.0 are rounded once to the nearest f32"⟩,
  ⟨"wgsl_f32_ast_semantics_scope", .assumed, "WGSL specification (W3C CRD, 28 November 2026) § 3.5.2, § 15.7.2, § 15.7.3, § 15.7.4, § 15.7.4.1, § 15.7.5, § 15.7.6; Evidentc.Wgsl",
    "where the WGSL AST's f32 semantics with Evidentc.Binary32.rne can differ from a WGSL implementation of rayleigh: WGSL fixes no rounding mode for * (§ 15.7.2, § 15.7.4.1, rounded up or down), / is 2.5 ULP for |y| in [2^-126, 2^126] and undefined outside (§ 15.7.4.1), subnormal inputs and outputs may be flushed to zero (§ 15.7.2), the sign of zero may be ignored (§ 15.7.2), an overflow, infinity or NaN at run time gives an indeterminate value (§ 15.7.2, § 15.7.3), operations may be reassociated or fused (§ 15.7.5), and literals are converted through AbstractFloat, each step rounded up or down (§ 3.5.2, § 15.7.6). Outside these cases the semantics is assumed to be what WGSL computes; the proven claims about the WGSL AST carry over to a WGSL implementation only within that scope"⟩,
  ⟨"wgsl_f32_literal_rounding", .unknown, "none: WGSL converts literals through AbstractFloat and does not fix the rounding",
    "whether the WGSL literals 0.00124062 and 1000.0 evaluate to the nearest f32 to their decimal values"⟩,
  ⟨"bounded_numeric_error", .unknown, "none",
    "no bound on |f32 result − real formula| has been established"⟩,
  ⟨"finite_on_positive_inputs", .refuted, "edge_cpu.rs (this experiment)",
    "positive f32 inputs whose λ^4 underflows to 0 give +inf"⟩,
  ⟨"finite_on_visible_band", .tested, "CPU and WebGPU (software renderer) runs of an earlier hand-written generator, 11 points 415–685 nm",
    "finite values at the 11 sampled wavelengths only"⟩
]

def generated : Except String FExpr := do
  let some sol := solveMul .beta skyRel | throw "no solving rule applies to the relation"
  let some f := lower skyBinding sol.value | throw "the derived formula cannot be lowered"
  pure f

/-- The checked lowerings to the Rust and WGSL ASTs. -/
def generatedAsts : Except String (Rust.F32FnDef × Wgsl.F32FnDef) := do
  let f ← generated
  let some r := rustFnOf "rayleigh" "wavelength_nm" f | throw "the f32 expression cannot be lowered to Rust"
  let some w := wgslFnOf "rayleigh" "wavelength_nm" f | throw "the f32 expression cannot be lowered to WGSL"
  pure (r, w)

def manifest (expr : String) : String :=
  Json.objectLines 0 [
    ("model", Json.str "sky rayleigh, sea level"),
    ("relation", Json.str "beta * lam^4 = k"),
    ("domain", Json.str "0 < lam (µm)"),
    ("derivation", "[" ++ Json.inlineObject [
      ("rule", Json.str "solveMul"), ("result", Json.str "beta = k / lam^4"),
      ("side_condition", Json.str "lam^4 != 0"),
      ("discharged_by", Json.str "DeriveRayleigh.sky_nonzero from 0 < lam")] ++ "]"),
    ("lowering", Json.inlineObject [
      ("target", Json.str "f32"), ("lam", Json.str "wavelength_nm / 1000.0"),
      ("k", Json.str "0.00124062"), ("pow4", Json.str "square twice, no sharing"),
      ("reassociation", Json.str "none")]),
    ("expression", Json.str expr),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  let (r, w) ← match generatedAsts with
    | .ok fs => pure fs
    | .error e => throw (IO.userError e)
  match args with
  | ["f32-example", target] =>
    match f32ExampleAsts, target with
    | .ok (er, _), "rust" => IO.println er.print; pure 0
    | .ok (_, ew), "wesl" => IO.println ew.print; pure 0
    | .error e, _ => IO.eprintln e; pure 1
    | _, _ => IO.eprintln "usage: generate f32-example (rust | wesl)"; pure 2
  | ["rust"] => IO.println r.print; pure 0
  | ["wesl"] => IO.println w.print; pure 0
  | ["manifest"] => IO.println (manifest r.result.print); pure 0
  -- spec: claim=level,claim=level  (level: proven | tested)
  | ["check", spec] => runCheck claims spec
  | _ =>
    IO.eprintln "usage: generate (rust | wesl | manifest | check claim=level,... | f32-example (rust | wesl))"; pure 2
