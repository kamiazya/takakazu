import DeriveRayleigh

/-!
Generator. Code is produced by running `solveMul` on the author's relation and then
`lower`, not from a hand-written formula. The manifest lists each claim with its status
and evidence; `--require` reports claims whose status does not satisfy the request.
-/

open DeriveRayleigh

inductive Status where
  | proven
  | tested
  | assumed
  | unknown
  | refuted
  deriving BEq, Repr

def Status.text : Status → String
  | .proven => "proven"
  | .tested => "tested"
  | .assumed => "assumed"
  | .unknown => "unknown"
  | .refuted => "refuted"

structure Claim where
  name : String
  status : Status
  evidence : String
  scope : String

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

def satisfies (required : Status) (actual : Status) : Bool :=
  match required with
  | .proven => actual == .proven
  | .tested => actual == .proven || actual == .tested
  | _ => true

def generated : Except String FExpr := do
  let some sol := solveMul .beta skyRel | throw "no solving rule applies to the relation"
  let some f := lower skyBinding sol.value | throw "the derived formula cannot be lowered"
  pure f

def jsonStr (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\""

def manifest (expr : String) : String :=
  let cs := claims.map fun c =>
    "    {\"claim\": " ++ jsonStr c.name ++ ", \"status\": " ++ jsonStr c.status.text ++
    ", \"evidence\": " ++ jsonStr c.evidence ++ ", \"scope\": " ++ jsonStr c.scope ++ "}"
  "{\n" ++
  "  \"model\": \"sky rayleigh, sea level\",\n" ++
  "  \"relation\": \"beta * lam^4 = k\",\n" ++
  "  \"domain\": \"0 < lam (µm)\",\n" ++
  "  \"derivation\": [{\"rule\": \"solveMul\", \"result\": \"beta = k / lam^4\", \"side_condition\": \"lam^4 != 0\", \"discharged_by\": \"DeriveRayleigh.sky_nonzero from 0 < lam\"}],\n" ++
  "  \"lowering\": {\"target\": \"f32\", \"lam\": \"wavelength_nm / 1000.0\", \"k\": \"0.00124062\", \"pow4\": \"square twice, no sharing\", \"reassociation\": \"none\"},\n" ++
  "  \"expression\": " ++ jsonStr expr ++ ",\n" ++
  "  \"claims\": [\n" ++ ",\n".intercalate cs ++ "\n  ]\n}"

def parseStatus : String → Option Status
  | "proven" => some .proven
  | "tested" => some .tested
  | _ => none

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
  | ["check", spec] =>
    -- spec: claim=level,claim=level  (level: proven | tested)
    let mut unmet : List String := []
    for item in spec.splitOn "," do
      match item.splitOn "=" with
      | [name, lvl] =>
        let some req := parseStatus lvl | throw (IO.userError s!"unknown level {lvl}")
        match claims.find? (·.name == name) with
        | none => unmet := unmet ++ [s!"{name}: no such claim"]
        | some c =>
          if !satisfies req c.status then
            unmet := unmet ++ [s!"{name}: required {lvl}, actual {c.status.text} ({c.scope})"]
      | _ => throw (IO.userError s!"bad requirement {item}")
    if unmet.isEmpty then
      IO.println "requirements met"; pure 0
    else
      IO.eprintln "requirements unmet:"
      for u in unmet do IO.eprintln s!"  {u}"
      pure 1
  | _ =>
    IO.eprintln "usage: generate (rust | wesl | manifest | check claim=level,...)"; pure 2
