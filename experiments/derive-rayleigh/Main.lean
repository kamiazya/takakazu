import DeriveRayleigh
import Evidentc

/-!
Generator. Code is produced by running `solveMul` on the author's relation, then `lower`,
then the checked lowerings `rustFnOf` and `wgslFnOf`, which translate the f32 expression to
an `f32` program of the shared IR, apply the exact rewrites of `Evidentc.Ir.F32Program.rewrite`
(recorded in the member `rewrites` of the manifest), and lower it with the shared checked
lowerings to the Rust and WGSL ASTs, whose printers write the code; it is not written from a hand-written formula. The manifest
lists each claim with its status and evidence; `check` reports claims whose status does not
satisfy the request; `cost` prints the static cost of the emitted functions
(`Evidentc.Cost`), the member `cost` of the manifest, which check.sh compares with the
committed `cost.json`. The claim model, the manifest's JSON and the requirement checker come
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
example := @Binary32Real.ofRat_rel
example := @Binary32Real.ofRat_exact
example := @Binary32Real.mul_rel
example := @Binary32Real.div_rel
example := @Binary32Real.add_rel
example := @Binary32Real.sub_rel
example := @Binary32Real.ofDecimal_rel
example := @Binary32Real.ofDecimal_exact
example := @Binary32Real.rneAllowed_within
example := @Binary32Real.Expr.allowed_rel
example := @Binary32Real.ofRat_err
example := @DeriveRayleigh.sky_f32_error
example := @DeriveRayleigh.sky_rne_bound_lt
example := @DeriveRayleigh.sky_wgsl_error
example := @DeriveRayleigh.sky_cpu_gpu
example := @DeriveRayleigh.skyProgram_eq
example := @DeriveRayleigh.sky_wgsl_error_shared
example := @DeriveRayleigh.sky_cpu_gpu_shared
example := @DeriveRayleigh.skyEmitted_ofIr
example := @DeriveRayleigh.skyProgram_rewrite
example := @DeriveRayleigh.allowedEmitted_inlined
example := @Binary32Real.Expr.allowed_subst
example := @Evidentc.Ir.F32Program.rewrite_evalWith
example := @Evidentc.Ir.F32Program.rewrite_eval
example := @Evidentc.Ir.F32Program.rewrite_checked
example := @Evidentc.Ir.F32Program.rewrite_toRust?_eval
example := @Evidentc.Ir.F32Program.rewrite_toWgsl?_eval
example := @Binary32Real.Expr.AllowedLet.subst
example := @Evidentc.Ir.FExpr.pow_evalWith_powTree
example := @Evidentc.Ir.FExpr.powTree_four
example := @Evidentc.Ir.FExpr.toRust_pow
example := @Evidentc.Ir.FExpr.toWgsl_pow
example := @DeriveRayleigh.sky_recip_error
example := @DeriveRayleigh.sky_recip_bound
example := @DeriveRayleigh.skyProgram_skyIr
example := @DeriveRayleigh.skyProgram_ofIr
example := @Binary32Real.rewriteDivRecip_allowed_decls
example := @Binary32Real.recipAllowed_within

/-- The claims `cpu_gpu_agreement_model_rust` and `cpu_gpu_agreement_model_wesl`: one theorem bounds
the distance between the results allowed to the WGSL on the GPU and the Rust result on the CPU, so
the claim of each target has the same text. -/
def cpuGpuAgreementModel (id : String) : Claim :=
  ⟨id, .proven, "DeriveRayleigh.sky_cpu_gpu, DeriveRayleigh.sky_cpu_gpu_shared (with DeriveRayleigh.skyEmitted_ofIr)",
    "for every finite f32 input x with 1 ≤ x ≤ 10^6, every result that wgslAllowed allows, for the expression and for the generated code with lambda_um and cse_0 each computed once, is within 43·u (about 2.56e-6) relative of the Evidentc.Binary32.rne result; this is the tolerance between the GPU (WGSL) and the CPU (Rust) under wgsl_error_model, wgsl_f32_ast_semantics_scope (evaluation in the order written, no reassociation of * and / under § 15.7.5) and rust_f32_is_ieee_binary32 (all assumed)"⟩

/-- The claims `cpu_gpu_agreement_rust` and `cpu_gpu_agreement_wesl`: one run compares the WGSL on
the GPU with the Rust on the CPU, so the claim of each target has the same text. -/
def cpuGpuAgreement (id : String) : Claim :=
  ⟨id, .tested, "experiments/gpu-conformance/run-rayleigh.sh (run by hand, not in CI), recorded in experiments/gpu-conformance/records/rayleigh.json (run of 2026-12-05): the emitted WGSL on Mesa lavapipe (mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5, adapter \"llvmpipe (LLVM 20.1.2, 256 bits)\", a CPU Vulkan driver) through wgpu 30.0.2, against the emitted Rust compiled by rustc 1.97.1 (release profile) on x86_64 Linux; a negative control with k changed to 0.00124063 fails",
    "tolerance 43·u (u = 2^-24, about 2.56e-6) relative to the CPU result, the bound of cpu_gpu_agreement_model_rust and cpu_gpu_agreement_model_wesl: on every f32 input from 1 to 10^6 (166994945 inputs) the GPU result is finite and within it; all 166994945 results were bit-identical on this platform (compared under bit equality up to NaN, scripts/f32_results.rs, and 0 results were NaN, so this is plain bit equality). Says nothing about other drivers or GPU hardware"⟩

def claims : List Claim := [
  ⟨"real_model_equivalence", .proven, "DeriveRayleigh.sky_equiv",
    "over ℝ, for 0 < λ: β·λ^4 = k ↔ β = k/λ^4"⟩,
  ⟨"side_condition_required", .proven, "DeriveRayleigh.sky_equiv_needs_condition",
    "the equivalence is false without λ^4 ≠ 0 (λ = 0, k = 0, β = 1)"⟩,
  ⟨"lowering_preserves_real_semantics", .proven, "DeriveRayleigh.sky_lower_real",
    "read over ℝ without rounding, the emitted expression equals k/λ^4 with λ = nm/1000, k = 0.00124062"⟩,
  ⟨"ir_denotes_f32_expression_rne", .proven, "DeriveRayleigh.sky_ir_eval, Evidentc.Ir.FExpr.pow_evalWith_powTree, Evidentc.Ir.F32Program.rewrite_eval",
    "the f32 expression is translated to an f32 program of the shared IR (Evidentc.Ir.F32Program), whose semantics (Evidentc.Ir.F32Program.eval) is IEEE 754 binary32 with round-to-nearest-even on bit patterns (Evidentc.Binary32.rne); the program declares λ = wavelength_nm / 1000.0 once, as lambda_um, and computes λ^4 as the IR's power lambda_um ^ 4 (DeriveRayleigh.skyProgram_eq), which means the product tree (lambda_um * lambda_um) * (lambda_um * lambda_um), three roundings (Evidentc.Ir.FExpr.pow_evalWith_powTree, Evidentc.Ir.FExpr.powTree_four); the code is lowered from that program after the exact rewrite of f32_rewrites_keep_bits, which computes the square lambda_um * lambda_um once, as cse_0, and the result as 0.00124062 / (cse_0 * cse_0); on every input bit pattern both programs return the f32 expression read in Evidentc.Binary32.rne, one rounding per literal and per operation of the expression, and the same value as computing λ and λ^2 at each use, since Binary32.rne is a function of its operands"⟩,
  ⟨"f32_rewrites_keep_bits", .proven, "Evidentc.Ir.F32Program.rewrite_evalWith, Evidentc.Ir.F32Program.rewrite_eval, Evidentc.Ir.F32Program.rewrite_checked, DeriveRayleigh.skyProgram_rewrite",
    "rayleigh is lowered from the IR program after the rewrites of Evidentc.Ir.F32Program.rewrite, listed in the member rewrites of this manifest: the power lambda_um ^ 4 written as its product tree, and its repeated square lambda_um * lambda_um computed once, as the f32 declaration cse_0 (DeriveRayleigh.skyProgram_rewrite); the rewritten program returns the same value as the original over every binary32 interface whose operations are functions of their operands, so the same bits in Evidentc.Binary32.rne on every input, NaN, infinities and signed zeros included (a NaN result is the model's single quiet NaN, so nothing is claimed about NaN payloads on a target); no rewrite that changes the rounding is applied. The static cost (member cost) has two f32 multiplications in place of three"⟩,
  ⟨"rust_ast_denotes_f32_expression", .proven, "DeriveRayleigh.rustFnOf_evalF32, Evidentc.Ir.F32Program.toRust?_eval",
    "lowered through the shared IR and its checked Rust lowering, for every binary32 interface ops (Evidentc.Binary32Ops, Evidentc.Binary32.rne included), the Rust AST's f32 semantics returns the f32 expression read over ops, on every input"⟩,
  ⟨"wgsl_ast_denotes_f32_expression", .proven, "DeriveRayleigh.wgslFnOf_evalF32, Evidentc.Ir.F32Program.toWgsl?_eval, Evidentc.Ir.F32Program.toWgsl?_noConstArith",
    "lowered through the shared IR and its checked WGSL lowering, for every binary32 interface ops (Evidentc.Binary32Ops, Evidentc.Binary32.rne included), the WGSL AST's f32 semantics returns the f32 expression read over ops, on every input, and no * or / of it is a const-expression"⟩,
  ⟨"ast_exact_reading_is_derived_formula_rust", .proven, "DeriveRayleigh.sky_ast_exact",
    "read with exact real arithmetic in place of binary32 (literal m/10^e, no rounding), the Rust AST returns k/λ^4 with λ = nm/1000, k = 0.00124062"⟩,
  ⟨"ast_exact_reading_is_derived_formula_wesl", .proven, "DeriveRayleigh.sky_ast_exact",
    "read with exact real arithmetic in place of binary32 (literal m/10^e, no rounding), the WGSL AST returns k/λ^4 with λ = nm/1000, k = 0.00124062"⟩,
  ⟨"rust_f32_is_ieee_binary32", .assumed, "Rust reference (f32 is IEEE-754 binary32)",
    "Rust f32 *, / and the conversion of decimal literals are IEEE-754 binary32 with round-to-nearest-even, so the Rust AST's ops is that instance (Evidentc.Binary32.rne) up to the bits of NaN results: Binary32.rne returns the quiet NaN 0x7FC00000, while a NaN result of Rust is any NaN, its sign and payload unspecified and not necessarily a function of the operands (Evidentc.Binary32, section NaN results), so results are compared with bit equality up to NaN (scripts/f32_results.rs)"⟩,
  ⟨"wgsl_f32_is_ieee_binary32", .unknown, "none: the WGSL specification does not guarantee it, so it is not assumed",
    "WGSL f32 *, / and the conversion of decimal literals are IEEE-754 binary32 with round-to-nearest-even. WGSL fixes no rounding mode, requires only 2.5 ULP for x / y, may flush subnormals to zero, may give an indeterminate value on overflow, infinity or NaN, and converts literals through AbstractFloat"⟩,
  ⟨"f32_literal_rounding", .assumed, "Rust reference",
    "in Rust, the decimal literals 0.00124062 and 1000.0 are rounded once to the nearest f32"⟩,
  ⟨"wgsl_f32_ast_semantics_scope", .assumed, "WGSL specification (W3C CRD, 28 November 2026) § 3.5.2, § 15.7.2, § 15.7.3, § 15.7.4, § 15.7.4.1, § 15.7.5, § 15.7.6; Evidentc.Wgsl",
    "where the WGSL AST's f32 semantics with Evidentc.Binary32.rne can differ from a WGSL implementation of rayleigh: WGSL fixes no rounding mode for * (§ 15.7.2, § 15.7.4.1, rounded up or down), / is 2.5 ULP for |y| in [2^-126, 2^126] and undefined outside (§ 15.7.4.1), subnormal inputs and outputs may be flushed to zero (§ 15.7.2), the sign of zero may be ignored (§ 15.7.2), an overflow, infinity or NaN at run time gives an indeterminate value (§ 15.7.2, § 15.7.3), operations may be reassociated or fused (§ 15.7.5), and literals are converted through AbstractFloat, each step rounded up or down (§ 3.5.2, § 15.7.6). Outside these cases the semantics is assumed to be what WGSL computes; the proven claims about the WGSL AST carry over to a WGSL implementation only within that scope"⟩,
  ⟨"wgsl_f32_literal_rounding", .unknown, "none: WGSL converts literals through AbstractFloat and does not fix the rounding",
    "whether the WGSL literals 0.00124062 and 1000.0 evaluate to the nearest f32 to their decimal values"⟩,
  ⟨"f32_standard_model", .proven, "Binary32Real.ofRat_rel, Binary32Real.ofRat_exact, Binary32Real.mul_rel, Binary32Real.div_rel, Binary32Real.add_rel, Binary32Real.sub_rel, Binary32Real.ofDecimal_rel, Binary32Real.ofDecimal_exact (package experiments/binary32-real)",
    "for Evidentc.Binary32 (round-to-nearest-even) read over ℝ: if the exact result t of +, -, *, / or a decimal literal has 2^-126 ≤ |t| < 2^127, the result is finite, nonzero, and equal to t·(1+δ) with |δ| ≤ u = 2^-24; a decimal literal whose value is an integer in [1, 2^24) is exact. This is the range that the error composition uses. Results in the top binade [2^127, 2^128 − 2^103) and subnormal results (with an absolute error of at most 2^-150) are covered by Binary32Real.ofRat_err, which this experiment does not use; overflow is not covered"⟩,
  ⟨"bounded_numeric_error", .proven, "DeriveRayleigh.sky_f32_error, DeriveRayleigh.sky_rne_bound_lt (from f32_standard_model, composed by Binary32Real.Expr.allowed_rel)",
    "for every finite f32 input x with 1 ≤ x ≤ 10^6 (wavelength in nm), the f32 expression read in Evidentc.Binary32.rne (the IR's semantics, sky_ir_eval) is finite and |result − k/λ^4| ≤ ((1+u)^2/(1−u)^7 − 1)·k/λ^4 with λ = x/1000, k = 0.00124062, u = 2^-24; the bound is below 9.0000026·u < 5.37e-7. The input is taken as exact. It carries over to the Rust code under rust_f32_is_ieee_binary32 (assumed), and not to WGSL (see wgsl_numeric_error_bound)"⟩,
  ⟨"rewritten_div_recip_numeric_error", .proven, "DeriveRayleigh.sky_recip_error, DeriveRayleigh.sky_recip_bound (with DeriveRayleigh.skyProgram_skyIr, DeriveRayleigh.skyProgram_ofIr, Binary32Real.rewriteDivRecip_allowed_decls, Binary32Real.recipAllowed_within)",
    "not about the generated code, which does not apply this rewrite: if the sky model's IR program were rewritten by the opt-in Evidentc.Ir.F32Program.rewriteDivRecip (which replaces lambda_um = x / 1000.0 by x * 0.001, the literal denoting rne(1/1000), checked by evaluation with #guard), then for every finite f32 input x with 1 ≤ x ≤ 10^6 every value of the rewritten program in Evidentc.Binary32.rne is finite and |result − k/λ^4| ≤ ((1+u)(1+v)/((1−v)^4 (1−u)^3) − 1)·k/λ^4 with v = 2u + u^2, below 14.00001·u; larger than the bound of bounded_numeric_error (about 9·u), since the rounding of λ, counted four times, is v in place of u. The error model Binary32Real.recipModel counts every division at v, the one not replaced included, so the bound is not claimed to be the least. The input is taken as exact"⟩,
  ⟨"rust_error_within_bound", .tested, "edge_cpu.rs (this experiment), run by check.sh: rustc -O, on the machine that runs check.sh (in CI, x86_64 Linux)",
    "the compiled Rust rayleigh on every f32 input from 1 to 10^6 (166994945 inputs) is finite and within the bound of bounded_numeric_error of k/λ^4 computed in f64 (plus 2^-49 for the f64 reference's own error); the largest observed relative error was 7.95·u on x86_64 Linux"⟩,
  ⟨"wgsl_error_model", .assumed, "WGSL specification (W3C CRD, 28 November 2026) § 3.5.2, § 15.7.2, § 15.7.4.1, § 15.7.6; the argument in DeriveRayleigh/ErrorBound.lean",
    "on normal values, every result that WGSL allows is in DeriveRayleigh.wgslAllowed: x * y is rounded up or down (within 2u·|t|, since both neighbours of a normal t are within one spacing ≤ 2^-23·|t|), x / y is within 2.5 ULP for |y| in [2^-126, 2^126] (within 5u·|t|), a decimal literal goes through AbstractFloat (binary64) and then f32, each step rounded up or down (within 2u + 2^-51), and an integer literal below 2^24 is kept. Reassociation and fusion (§ 15.7.5) are not modelled; the expression has no addition to fuse. Flushed subnormals do not arise on the domain, where every value is normal"⟩,
  ⟨"wgsl_numeric_error_bound", .proven, "DeriveRayleigh.sky_wgsl_error, DeriveRayleigh.sky_wgsl_error_shared (with DeriveRayleigh.wgslAllowed_within, DeriveRayleigh.sky_wgsl_bound_le, Binary32Real.Expr.AllowedLet.subst, Binary32Real.Expr.allowed_subst, DeriveRayleigh.allowedEmitted_inlined, DeriveRayleigh.skyEmitted_ofIr)",
    "for every finite f32 input x with 1 ≤ x ≤ 10^6, every result that wgslAllowed allows for the expression, each operation occurrence choosing its result independently, is finite and within 33.0001·u (about 1.97e-6) relative of k/λ^4; so is every result of the generated code, which evaluates lambda_um = x / 1000.0 once and cse_0 = lambda_um * lambda_um once, and reads each one result at every use (sky_wgsl_error_shared: those results are among the former; its declarations and result are the rewritten IR program's, translated to Binary32Real.Expr, by skyEmitted_ofIr). Whether sharing could make the bound smaller is not proven here; that it does not (one rounding raised to a power has the same extremes as as many independent ones) is an observation, not a theorem. It applies to a WGSL implementation under wgsl_error_model and wgsl_f32_ast_semantics_scope (assumed)"⟩,
  cpuGpuAgreementModel "cpu_gpu_agreement_model_rust",
  cpuGpuAgreementModel "cpu_gpu_agreement_model_wesl",
  cpuGpuAgreement "cpu_gpu_agreement_rust",
  cpuGpuAgreement "cpu_gpu_agreement_wesl",
  ⟨"finite_on_positive_inputs", .refuted, "edge_cpu.rs (this experiment)",
    "positive f32 inputs whose λ^4 underflows to 0 give +inf"⟩,
  ⟨"finite_on_visible_band", .tested, "edge_cpu.rs (this experiment), run by check.sh: rustc -O, on the machine that runs check.sh (in CI, x86_64 Linux)",
    "the compiled Rust rayleigh gives finite values at the 11 sampled visible wavelengths 415, 445, 475, 505, 535, 550, 565, 595, 625, 655 and 685 nm only. Says nothing about other inputs or about the WGSL code"⟩
]

/-- Claims about a hand-written reference, `0.00124062 / (x / 1000.0).powi(4)`, whose bits
depend on the build profile: Rust leaves the precision of `f32::powi` unspecified, and an
optimised build evaluates `powi` of a constant at compile time. One claim per build profile
(`Evidentc.BuildProfileClaim`); `reference_cpu.rs` is the evidence, and `check.sh` checks the
counts in the scopes. -/
def buildProfileClaims : List BuildProfileClaim := [
  { id := "powi_reference_bits_release", buildProfile := "release", status := .refuted,
    evidence := "reference_cpu.rs (this experiment), run by check.sh: rustc -C opt-level=3 (the optimisation level of Cargo's release profile), rustc 1.97.1 on x86_64 Linux",
    scope := "the generated rayleigh returns the bits of the hand-written reference 0.00124062 / (x / 1000.0).powi(4): refuted in this build, where they differ at 455 of the 1000 wavelengths 1, 2, ..., 1000 nm written as constants (the optimiser evaluates the reference's powi of a constant at compile time, computing λ^4 in f64 and rounding it to f32, instead of rounding the f32 products λ·λ and (λ·λ)·(λ·λ)); they are the same on every f32 input from 1 to 10^6 (166994945 inputs) read at run time. Compared under bit equality up to NaN (scripts/f32_results.rs, the relation that experiments/target-capabilities calls Relation.upToNaN: the same bits, the sign of zero included, on results that are not NaN, and a NaN for a NaN whatever its bits): 0 of the constant results and 0 of the run-time results were NaN on both sides, so the differences and the agreement are of plain bits" },
  { id := "powi_reference_bits_debug", buildProfile := "debug", status := .tested,
    evidence := "reference_cpu.rs (this experiment), run by check.sh: rustc -C opt-level=0 -C debug-assertions=on -C overflow-checks=on (the optimisation and checks of Cargo's dev profile), rustc 1.97.1 on x86_64 Linux",
    scope := "the generated rayleigh returns the bits of the hand-written reference 0.00124062 / (x / 1000.0).powi(4) at the 1000 wavelengths 1, 2, ..., 1000 nm written as constants and on every f32 input from 1 to 10^6 (166994945 inputs) read at run time, in this build only, under bit equality up to NaN (scripts/f32_results.rs, the relation that experiments/target-capabilities calls Relation.upToNaN: the same bits, the sign of zero included, on results that are not NaN, and a NaN for a NaN whatever its bits): 0 of the constant results and 0 of the run-time results were NaN on both sides, so this is plain bit equality; the standard library does not specify what powi computes" },
  { id := "powi_reference_within_bound_release", buildProfile := "release", status := .tested,
    evidence := "reference_cpu.rs (this experiment), run by check.sh: rustc -C opt-level=3, rustc 1.97.1 on x86_64 Linux",
    scope := "the hand-written reference 0.00124062 / (x / 1000.0).powi(4), in this build, is finite and within the bound of bounded_numeric_error of k/λ^4 computed in f64 (plus 2^-49 for the f64 formula's own error) at the 1000 constant wavelengths 1, 2, ..., 1000 nm and on every f32 input from 1 to 10^6 read at run time" },
  { id := "powi_reference_within_bound_debug", buildProfile := "debug", status := .tested,
    evidence := "reference_cpu.rs (this experiment), run by check.sh: rustc -C opt-level=0 -C debug-assertions=on -C overflow-checks=on, rustc 1.97.1 on x86_64 Linux",
    scope := "the hand-written reference 0.00124062 / (x / 1000.0).powi(4), in this build, is finite and within the bound of bounded_numeric_error of k/λ^4 computed in f64 (plus 2^-49 for the f64 formula's own error) at the 1000 constant wavelengths 1, 2, ..., 1000 nm and on every f32 input from 1 to 10^6 read at run time" }
]

-- Every claim id is used once, and each profile claim's id names its profile.
#guard claimsWellFormed claims buildProfileClaims

/-- The claims of the f32 example program (`DeriveRayleigh.f32Example`), a control: no bound
on its error has been established, so a requirement of `bounded_numeric_error=proven` must
fail for it. -/
def f32ExampleClaims : List Claim := [
  ⟨"bounded_numeric_error", .unknown, "none",
    "no bound on the f32 error of f32_ops has been established (it subtracts, so no relative bound follows from the standard model)"⟩
]

def generated : Except String FExpr := do
  let some sol := solveMul .beta skyRel | throw "no solving rule applies to the relation"
  let some f := lower skyBinding sol.value | throw "the derived formula cannot be lowered"
  pure f

/-- The checked lowerings to the Rust and WGSL ASTs, and the record of the rewrites applied
to the IR program they are lowered from (`Evidentc.Ir.F32Program.rewrite`). -/
def generatedAsts : Except String (Rust.F32FnDef × Wgsl.F32FnDef × Ir.Log) := do
  let f ← generated
  let some r := rustFnOf "rayleigh" "wavelength_nm" (some skyShared) f
    | throw "the f32 expression cannot be lowered to Rust"
  let some w := wgslFnOf "rayleigh" "wavelength_nm" (some skyShared) f
    | throw "the f32 expression cannot be lowered to WGSL"
  let some p := irProgramOf "wavelength_nm" (some skyShared) f
    | throw "the f32 expression cannot be translated to the IR"
  pure (r, w, p.rewrite.2)

/-- The static cost of the emitted functions (`Evidentc.Cost`), as the manifest member `cost` at
nesting depth `depth`. -/
def costMember (depth : Nat) (r : Rust.F32FnDef) (w : Wgsl.F32FnDef) : String :=
  Cost.manifestMember depth [Cost.ofRustF32 r] [Cost.ofWgslF32 w]

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "real_model_equivalence" | "side_condition_required" | "f32_standard_model" =>
    some (.shared, .model)
  | "lowering_preserves_real_semantics" | "ir_denotes_f32_expression_rne"
  | "f32_rewrites_keep_bits" | "bounded_numeric_error" | "rewritten_div_recip_numeric_error" =>
    some (.shared, .lowering)
  | "rust_ast_denotes_f32_expression" | "ast_exact_reading_is_derived_formula_rust" =>
    some (.rust, .lowering)
  | "wgsl_ast_denotes_f32_expression" | "ast_exact_reading_is_derived_formula_wesl" =>
    some (.wesl, .lowering)
  | "f32_literal_rounding" | "rust_error_within_bound" | "finite_on_positive_inputs"
  | "finite_on_visible_band" | "cpu_gpu_agreement_model_rust" | "cpu_gpu_agreement_rust"
  | "powi_reference_bits_release" | "powi_reference_bits_debug"
  | "powi_reference_within_bound_release" | "powi_reference_within_bound_debug" =>
    some (.rust, .execution)
  | "wgsl_f32_ast_semantics_scope" | "wgsl_f32_literal_rounding" | "wgsl_error_model"
  | "wgsl_numeric_error_bound" | "cpu_gpu_agreement_model_wesl" | "cpu_gpu_agreement_wesl" =>
    some (.wesl, .execution)
  | _ => none

#guard Report.allPlaced places (withBuildProfiles claims buildProfileClaims)

def manifest (expr cost rewrites : String) : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "sky rayleigh, sea level"),
    ("relation", Json.str "beta * lam^4 = k"),
    ("domain", Json.str "0 < lam (µm)"),
    ("derivation", "[" ++ Json.inlineObject [
      ("rule", Json.str "solveMul"), ("result", Json.str "beta = k / lam^4"),
      ("side_condition", Json.str "lam^4 != 0"),
      ("discharged_by", Json.str "DeriveRayleigh.sky_nonzero from 0 < lam")] ++ "]"),
    ("lowering", Json.inlineObject [
      ("target", Json.str "f32"), ("lam", Json.str "wavelength_nm / 1000.0"),
      ("k", Json.str "0.00124062"), ("pow4", Json.str "the IR power lambda_um ^ 4, the product tree (lambda_um * lambda_um) * (lambda_um * lambda_um), whose square the exact rewrite computes once, as cse_0 (member rewrites)"),
      ("shared", Json.str "lam computed once, as lambda_um; lam^2 computed once, as cse_0"),
      ("reassociation", Json.str "none")]),
    ("expression", Json.str expr),
    ("cost", cost),
    ("rewrites", rewrites),
    ("claims", (← Report.placedClaimsJson 1 places claims buildProfileClaims))]

def main (args : List String) : IO UInt32 := do
  let (r, w, log) ← match generatedAsts with
    | .ok fs => pure fs
    | .error e => throw (IO.userError e)
  match args with
  | ["f32-example", "check", spec] => runCheck f32ExampleClaims spec
  | ["f32-example", target] =>
    match f32ExampleAsts, target with
    | .ok (er, _), "rust" => IO.println er.print; pure 0
    | .ok (_, ew), "wesl" => IO.println ew.print; pure 0
    | .error e, _ => IO.eprintln e; pure 1
    | _, _ => IO.eprintln "usage: generate f32-example (rust | wesl)"; pure 2
  | ["rust"] => IO.println r.print; pure 0
  | ["wesl"] => IO.println w.print; pure 0
  | ["manifest"] =>
    let lets := r.lets.map fun (n, e) => s!"let {n}: f32 = {e.print}; "
    let rewrites := Ir.F32Program.rewritesMember 1 [("rayleigh", log)]
    IO.println (← IO.ofExcept (manifest (String.join lets ++ r.result.print) (costMember 1 r w)
      rewrites)); pure 0
  | ["cost"] => IO.println (costMember 0 r w); pure 0
  -- spec: claim=level,claim=level  (level: proven | tested)
  | ["check", spec] => runCheck (withBuildProfiles claims buildProfileClaims) spec
  | _ =>
    IO.eprintln "usage: generate (rust | wesl | manifest | cost | check claim=level,... | f32-example (rust | wesl | check claim=level,...))"; pure 2
