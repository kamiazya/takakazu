import DeriveRayleigh
import Evidentc

/-!
Generator. Code is produced by running `solveMul` on the author's relation and then
`lower`, not from a hand-written formula. The manifest lists each claim with its status
and evidence; `check` reports claims whose status does not satisfy the request. The claim
model, the manifest's JSON and the requirement checker come from the shared `Evidentc`
library.
-/

open DeriveRayleigh Evidentc

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @sky_equiv
example := @sky_equiv_needs_condition
example := @sky_lower_real
example := @solveMul_sound

def claims : List Claim := [
  ⟨"real_model_equivalence", .proven, "DeriveRayleigh.sky_equiv",
    "over ℝ, for 0 < λ: β·λ^4 = k ↔ β = k/λ^4"⟩,
  ⟨"side_condition_required", .proven, "DeriveRayleigh.sky_equiv_needs_condition",
    "the equivalence is false without λ^4 ≠ 0 (λ = 0, k = 0, β = 1)"⟩,
  ⟨"lowering_preserves_real_semantics", .proven, "DeriveRayleigh.sky_lower_real",
    "read over ℝ without rounding, the emitted expression equals k/λ^4 with λ = nm/1000, k = 0.00124062"⟩,
  ⟨"f32_literal_rounding", .assumed, "target language rules",
    "decimal literals 0.00124062 and 1000.0 are rounded once to the nearest f32 by the target compiler"⟩,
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
  let f ← match generated with
    | .ok f => pure f
    | .error e => throw (IO.userError e)
  let expr := f.emit
  match args with
  | ["rust"] =>
    IO.println ("pub fn rayleigh(wavelength_nm: f32) -> f32 {\n    " ++ expr ++ "\n}"); pure 0
  | ["wesl"] =>
    IO.println ("fn rayleigh(wavelength_nm: f32) -> f32 {\n    return " ++ expr ++ ";\n}"); pure 0
  | ["manifest"] => IO.println (manifest expr); pure 0
  -- spec: claim=level,claim=level  (level: proven | tested)
  | ["check", spec] => runCheck claims spec
  | _ =>
    IO.eprintln "usage: generate (rust | wesl | manifest | check claim=level,...)"; pure 2
