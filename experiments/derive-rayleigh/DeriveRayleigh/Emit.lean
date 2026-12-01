import DeriveRayleigh.Lower
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Lowering the f32 expression through the shared IR to the Rust and WGSL ASTs

The f32 expression becomes an `f32` program of the shared IR (`Evidentc.Ir.F32Program`)
with one `f32` parameter and no statements, and the shared checked lowerings
(`Evidentc.Ir.F32Program.toRust?`, `Evidentc.Ir.F32Program.toWgsl?`) turn it into
`rayleigh(wavelength_nm: f32) -> f32` (a `return` in WGSL). The Rust and WGSL ASTs, their
semantics and printers, the IR and the lowering proofs are in the shared library; this file
holds only the translation of this experiment's f32 expression to the IR and the proofs
about it. The shared lowering parenthesizes each operand of `*` and `/`, so the printed code
keeps the parenthesization of the earlier generators and can be compared byte for byte.
`x ^ 2` (`square`) becomes `(x) * (x)`, with no sharing.

The IR's `f32` semantics is stated for every binary32 interface (`Evidentc.Binary32Ops`);
the IR's own semantics is the instance `Evidentc.Binary32.rne`, IEEE 754 binary32 with
round-to-nearest-even. `FExpr.evalF32` reads the f32 expression over the same interface.
`sky_ir_eval` proves that the IR program's value is the f32 expression read in binary32
with round-to-nearest-even; `rustFnOf_evalF32` and `wgslFnOf_evalF32` prove that the ASTs
denote the expression for every interface. `FExpr.evalF32_exact` instantiates the interface
with exact real arithmetic, which connects the ASTs to the real reading `FExpr.evalReal`
and, through `sky_lower_real`, to the derived formula (`sky_ast_exact`).
-/

namespace DeriveRayleigh

open Evidentc

/-- The f32 reading of the expression over a binary32 interface `ops`: each literal is
converted by `ops.ofDecimal`, each operation is the one of `ops`, and `square a` is
`a * a`. -/
def FExpr.evalF32 {F : Type} (ops : Binary32Ops F) (x : F) : FExpr → F
  | .input _ => x
  | .lit m e => ops.ofDecimal m e
  | .mul a b => ops.mul (a.evalF32 ops x) (b.evalF32 ops x)
  | .div a b => ops.div (a.evalF32 ops x) (b.evalF32 ops x)
  | .square a => ops.mul (a.evalF32 ops x) (a.evalF32 ops x)

/-- Exact real arithmetic in place of binary32: a literal is its decimal value, a `u32` is
its value, and nothing is rounded. Not a model of `f32`; used to connect the ASTs to the
real reading. -/
noncomputable def exactOps : Binary32Ops ℝ :=
  ⟨fun m e => (m : ℝ) / 10 ^ e, (· * ·), (· / ·), (· + ·), (· - ·), fun n => (n.toNat : ℝ)⟩

/-- With exact arithmetic, the f32 reading is the real reading. -/
theorem FExpr.evalF32_exact (x : ℝ) (e : FExpr) : e.evalF32 exactOps x = e.evalReal x := by
  induction e <;> simp_all [FExpr.evalF32, FExpr.evalReal, exactOps]

/-- The sky expression read over `ops`: the rounding points of the generated code, one per
literal and one per operation. -/
theorem sky_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    skyFinite.evalF32 ops x =
      let um := ops.div x (ops.ofDecimal 10000 1)
      let sq := ops.mul um um
      ops.div (ops.ofDecimal 124062 8) (ops.mul sq sq) := rfl

/-! ## The shared IR -/

/-- The IR's `f32` expression; fails on an input not named `param`. -/
def FExpr.toIr (param : String) : FExpr → Option Ir.FExpr
  | .input n => if n = param then some (.var n) else none
  | .lit m e => some (.lit m e)
  | .mul a b => do pure (.mul (← a.toIr param) (← b.toIr param))
  | .div a b => do pure (.div (← a.toIr param) (← b.toIr param))
  | .square a => do
    let r ← a.toIr param
    pure (.mul r r)

/-- The IR program `fn(param: f32) -> f32 { e }`. -/
def irProgramOf (param : String) (e : FExpr) : Option Ir.F32Program := do
  let r ← e.toIr param
  pure { params := [(param, .f32)], body := [], decls := [], result := r }

theorem FExpr.toIr_evalWith {F : Type} (ops : Binary32Ops F) (param : String) (x : F) :
    ∀ (e : FExpr) (r : Ir.FExpr), e.toIr param = some r →
      r.evalWith ops [] [(param, x)] = some (e.evalF32 ops x) := by
  intro e
  induction e with
  | input n =>
    intro r h
    by_cases hn : n = param
    · subst hn
      simp only [FExpr.toIr, if_true, Option.some.injEq] at h
      subst h
      simp [Ir.FExpr.evalWith, FExpr.evalF32, List.lookup]
    · simp [FExpr.toIr, hn] at h
  | lit m e =>
    intro r h
    simp only [FExpr.toIr, Option.some.injEq] at h
    subst h
    rfl
  | mul a b iha ihb =>
    intro r h
    cases ha : a.toIr param <;> cases hb : b.toIr param <;>
      simp [FExpr.toIr, ha, hb] at h
    subst h
    simp [Ir.FExpr.evalWith, FExpr.evalF32, iha _ ha, ihb _ hb]
  | div a b iha ihb =>
    intro r h
    cases ha : a.toIr param <;> cases hb : b.toIr param <;>
      simp [FExpr.toIr, ha, hb] at h
    subst h
    simp [Ir.FExpr.evalWith, FExpr.evalF32, iha _ ha, ihb _ hb]
  | square a iha =>
    intro r h
    cases ha : a.toIr param <;> simp [FExpr.toIr, ha] at h
    subst h
    simp [Ir.FExpr.evalWith, FExpr.evalF32, iha _ ha]

/-- The IR program returns the f32 expression's value over every binary32 interface. -/
theorem irProgramOf_evalWith {F : Type} (param : String) (e : FExpr) (p : Ir.F32Program)
    (hp : irProgramOf param e = some p) (ops : Binary32Ops F) (x : F) :
    p.evalWith ops [.inr x] = some (e.evalF32 ops x) := by
  cases hr : e.toIr param <;> simp [irProgramOf, hr] at hp
  subst hp
  simp [Ir.F32Program.evalWith, Ir.bindParams, Ir.execStmts, Ir.execFDecls,
    FExpr.toIr_evalWith ops param x e _ hr]

/-- The sky model's IR program. -/
def skyProgram : Option Ir.F32Program := irProgramOf "wavelength_nm" skyFinite

/-- Claim `ir_denotes_f32_expression_rne`: the shared IR program of the sky expression
returns, under the IR's semantics (`Evidentc.Ir.F32Program.eval`, IEEE 754 binary32 with
round-to-nearest-even), the f32 expression read in `Evidentc.Binary32.rne`, on every input
bit pattern. -/
theorem sky_ir_eval : ∃ p, skyProgram = some p ∧
    ∀ x : BitVec 32, p.eval [.inr x] = some (skyFinite.evalF32 Binary32.rne x) :=
  ⟨_, rfl, fun x => irProgramOf_evalWith "wavelength_nm" skyFinite _ rfl Binary32.rne x⟩

/-! ## Rust -/

/-- The checked lowering through the shared IR to `pub fn name(param: f32) -> f32 { e }`. -/
def rustFnOf (name param : String) (e : FExpr) : Option Rust.F32FnDef := do
  let p ← irProgramOf param e
  match p.toRust? name with
  | .ok f => some f
  | .error _ => none

/-- Claim `rust_ast_denotes_f32_expression`: whenever the checked lowering succeeds, the
Rust AST returns the f32 expression's value on every input, for every binary32 interface
`ops`. -/
theorem rustFnOf_evalF32 {F : Type} (name param : String) (e : FExpr) (f : Rust.F32FnDef)
    (hf : rustFnOf name param e = some f) (ops : Binary32Ops F) (x : F) :
    f.evalF32 ops [.inr x] = some (e.evalF32 ops x) := by
  cases hp : irProgramOf param e with
  | none => simp [rustFnOf, hp] at hf
  | some p =>
    cases hr : p.toRust? name with
    | error _ => simp [rustFnOf, hp, hr] at hf
    | ok g =>
      simp only [rustFnOf, hp, hr, Option.bind_eq_bind, Option.some_bind,
        Option.some.injEq] at hf
      subst hf
      rw [Ir.F32Program.toRust?_eval ops name p g hr, irProgramOf_evalWith param e p hp]

/-! ## WGSL -/

/-- The checked lowering through the shared IR to `fn name(param: f32) -> f32 { return e; }`. -/
def wgslFnOf (name param : String) (e : FExpr) : Option Wgsl.F32FnDef := do
  let p ← irProgramOf param e
  match p.toWgsl? name with
  | .ok f => some f
  | .error _ => none

/-- Claim `wgsl_ast_denotes_f32_expression`: whenever the checked lowering succeeds, the
WGSL AST returns the f32 expression's value on every input, for every binary32 interface
`ops`, and no `*` or `/` of it is a const-expression. -/
theorem wgslFnOf_evalF32 {F : Type} (name param : String) (e : FExpr) (f : Wgsl.F32FnDef)
    (hf : wgslFnOf name param e = some f) (ops : Binary32Ops F) (x : F) :
    f.evalF32 ops [.inr x] = some (e.evalF32 ops x) ∧ f.noConstArith = true := by
  cases hp : irProgramOf param e with
  | none => simp [wgslFnOf, hp] at hf
  | some p =>
    cases hr : p.toWgsl? name with
    | error _ => simp [wgslFnOf, hp, hr] at hf
    | ok g =>
      simp only [wgslFnOf, hp, hr, Option.bind_eq_bind, Option.some_bind,
        Option.some.injEq] at hf
      subst hf
      exact ⟨by rw [Ir.F32Program.toWgsl?_eval ops name p g hr, irProgramOf_evalWith param e p hp],
        Ir.F32Program.toWgsl?_noConstArith name p g hr⟩

/-! ## The sky model -/

/-- Claim `ast_exact_reading_is_derived_formula`: both checked lowerings of the sky
expression succeed, and read with exact real arithmetic in place of binary32, the Rust
and WGSL ASTs return the derived formula `k / λ ^ 4` with `λ = nm / 1000` and
`k = 0.00124062`. -/
theorem sky_ast_exact :
    ∃ fr fw, rustFnOf "rayleigh" "wavelength_nm" skyFinite = some fr ∧
      wgslFnOf "rayleigh" "wavelength_nm" skyFinite = some fw ∧
      ∀ nm : ℝ, fr.evalF32 exactOps [.inr nm] = some (skySolution.value.eval (skyEnv nm)) ∧
        fw.evalF32 exactOps [.inr nm] = some (skySolution.value.eval (skyEnv nm)) := by
  refine ⟨_, _, rfl, rfl, fun nm => ⟨?_, ?_⟩⟩
  · rw [rustFnOf_evalF32 "rayleigh" "wavelength_nm" skyFinite _ rfl, FExpr.evalF32_exact,
      sky_lower_real]
  · rw [(wgslFnOf_evalF32 "rayleigh" "wavelength_nm" skyFinite _ rfl exactOps nm).1,
      FExpr.evalF32_exact, sky_lower_real]

end DeriveRayleigh
