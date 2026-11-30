import DeriveRayleigh.Lower
import Evidentc.Target.Rust
import Evidentc.Target.Wgsl

/-!
# Lowering the f32 expression to the Rust and WGSL ASTs

The Rust and WGSL ASTs, their semantics and their printers are in the shared library
(`Evidentc.Rust` and `Evidentc.Wgsl`); this file holds only the lowering of this
experiment's f32 expression to them and the proofs about that lowering.

The expression becomes the single tail expression of `rayleigh(wavelength_nm: f32) -> f32`
(a `return` in WGSL). Each operand of `*` and `/` is parenthesized, so the printed code
keeps the parenthesization of the earlier hand-written generator and can be compared byte
for byte. `x ^ 2` (`square`) becomes `(x) * (x)`, with no sharing.

The f32 semantics of the ASTs is over an abstract binary32 interface
(`Evidentc.Binary32Ops`): rounding is a parameter, and nothing about it is proven.
`FExpr.evalF32` reads the f32 expression over the same interface. `rustFnOf_evalF32` and
`wgslFnOf_evalF32` prove that the ASTs denote the expression for every interface, so for
whichever one the target implements. `FExpr.evalF32_exact` instantiates the interface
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

/-- Exact real arithmetic in place of binary32: a literal is its decimal value, and
nothing is rounded. Not a model of `f32`; used to connect the ASTs to the real reading. -/
noncomputable def exactOps : Binary32Ops ℝ :=
  ⟨fun m e => (m : ℝ) / 10 ^ e, (· * ·), (· / ·)⟩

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

/-! ## Rust -/

/-- The Rust expression; fails on an input not named `param`. -/
def FExpr.toRust (param : String) : FExpr → Option Rust.Expr
  | .input n => if n = param then some (.var n) else none
  | .lit m e => some (.f32Lit m e)
  | .mul a b => do pure (.bin .mul (.paren (← a.toRust param)) (.paren (← b.toRust param)))
  | .div a b => do pure (.bin .div (.paren (← a.toRust param)) (.paren (← b.toRust param)))
  | .square a => do
    let r ← a.toRust param
    pure (.bin .mul (.paren r) (.paren r))

/-- The checked lowering to `pub fn name(param: f32) -> f32 { e }`. -/
def rustFnOf (name param : String) (e : FExpr) : Option Rust.FnDef := do
  let r ← e.toRust param
  pure { name, param, paramTy := .f32, retTy := .f32, body := [], result := r }

theorem FExpr.toRust_evalF32 {F : Type} (ops : Binary32Ops F) (param : String) (x : F) :
    ∀ (e : FExpr) (r : Rust.Expr), e.toRust param = some r →
      r.evalF32 ops [(param, x)] = some (e.evalF32 ops x) := by
  intro e
  induction e with
  | input n =>
    intro r h
    by_cases hn : n = param
    · subst hn
      simp only [FExpr.toRust, if_true, Option.some.injEq] at h
      subst h
      simp [Rust.Expr.evalF32, FExpr.evalF32, List.lookup]
    · simp [FExpr.toRust, hn] at h
  | lit m e =>
    intro r h
    simp only [FExpr.toRust, Option.some.injEq] at h
    subst h
    rfl
  | mul a b iha ihb =>
    intro r h
    cases ha : a.toRust param <;> cases hb : b.toRust param <;>
      simp [FExpr.toRust, ha, hb] at h
    subst h
    simp [Rust.Expr.evalF32, FExpr.evalF32, iha _ ha, ihb _ hb]
  | div a b iha ihb =>
    intro r h
    cases ha : a.toRust param <;> cases hb : b.toRust param <;>
      simp [FExpr.toRust, ha, hb] at h
    subst h
    simp [Rust.Expr.evalF32, FExpr.evalF32, iha _ ha, ihb _ hb]
  | square a iha =>
    intro r h
    cases ha : a.toRust param <;> simp [FExpr.toRust, ha] at h
    subst h
    simp [Rust.Expr.evalF32, FExpr.evalF32, iha _ ha]

/-- Claim `rust_ast_denotes_f32_expression`: whenever the checked lowering succeeds, the
Rust AST returns the f32 expression's value on every input, for every binary32 interface
`ops`. -/
theorem rustFnOf_evalF32 {F : Type} (name param : String) (e : FExpr) (f : Rust.FnDef)
    (hf : rustFnOf name param e = some f) (ops : Binary32Ops F) (x : F) :
    f.evalF32 ops x = some (e.evalF32 ops x) := by
  cases hr : e.toRust param <;> simp [rustFnOf, hr] at hf
  subst hf
  simp [Rust.FnDef.evalF32, FExpr.toRust_evalF32 ops param x e _ hr]

/-! ## WGSL -/

/-- The WGSL expression; fails on an input not named `param`. -/
def FExpr.toWgsl (param : String) : FExpr → Option Wgsl.Expr
  | .input n => if n = param then some (.var n) else none
  | .lit m e => some (.f32Lit m e)
  | .mul a b => do pure (.bin .mul (.paren (← a.toWgsl param)) (.paren (← b.toWgsl param)))
  | .div a b => do pure (.bin .div (.paren (← a.toWgsl param)) (.paren (← b.toWgsl param)))
  | .square a => do
    let r ← a.toWgsl param
    pure (.bin .mul (.paren r) (.paren r))

/-- The checked lowering to `fn name(param: f32) -> f32 { return e; }`. -/
def wgslFnOf (name param : String) (e : FExpr) : Option Wgsl.FnDef := do
  let r ← e.toWgsl param
  pure { name, param, paramTy := .f32, retTy := .f32, body := [], result := r }

theorem FExpr.toWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (param : String) (x : F) :
    ∀ (e : FExpr) (r : Wgsl.Expr), e.toWgsl param = some r →
      r.evalF32 ops [(param, x)] = some (e.evalF32 ops x) := by
  intro e
  induction e with
  | input n =>
    intro r h
    by_cases hn : n = param
    · subst hn
      simp only [FExpr.toWgsl, if_true, Option.some.injEq] at h
      subst h
      simp [Wgsl.Expr.evalF32, FExpr.evalF32, List.lookup]
    · simp [FExpr.toWgsl, hn] at h
  | lit m e =>
    intro r h
    simp only [FExpr.toWgsl, Option.some.injEq] at h
    subst h
    rfl
  | mul a b iha ihb =>
    intro r h
    cases ha : a.toWgsl param <;> cases hb : b.toWgsl param <;>
      simp [FExpr.toWgsl, ha, hb] at h
    subst h
    simp [Wgsl.Expr.evalF32, FExpr.evalF32, iha _ ha, ihb _ hb]
  | div a b iha ihb =>
    intro r h
    cases ha : a.toWgsl param <;> cases hb : b.toWgsl param <;>
      simp [FExpr.toWgsl, ha, hb] at h
    subst h
    simp [Wgsl.Expr.evalF32, FExpr.evalF32, iha _ ha, ihb _ hb]
  | square a iha =>
    intro r h
    cases ha : a.toWgsl param <;> simp [FExpr.toWgsl, ha] at h
    subst h
    simp [Wgsl.Expr.evalF32, FExpr.evalF32, iha _ ha]

/-- Claim `wgsl_ast_denotes_f32_expression`: whenever the checked lowering succeeds, the
WGSL AST returns the f32 expression's value on every input, for every binary32 interface
`ops`. -/
theorem wgslFnOf_evalF32 {F : Type} (name param : String) (e : FExpr) (f : Wgsl.FnDef)
    (hf : wgslFnOf name param e = some f) (ops : Binary32Ops F) (x : F) :
    f.evalF32 ops x = some (e.evalF32 ops x) := by
  cases hr : e.toWgsl param <;> simp [wgslFnOf, hr] at hf
  subst hf
  simp [Wgsl.FnDef.evalF32, FExpr.toWgsl_evalF32 ops param x e _ hr]

/-! ## The sky model -/

/-- Claim `ast_exact_reading_is_derived_formula`: both checked lowerings of the sky
expression succeed, and read with exact real arithmetic in place of binary32, the Rust
and WGSL ASTs return the derived formula `k / λ ^ 4` with `λ = nm / 1000` and
`k = 0.00124062`. -/
theorem sky_ast_exact :
    ∃ fr fw, rustFnOf "rayleigh" "wavelength_nm" skyFinite = some fr ∧
      wgslFnOf "rayleigh" "wavelength_nm" skyFinite = some fw ∧
      ∀ nm : ℝ, fr.evalF32 exactOps nm = some (skySolution.value.eval (skyEnv nm)) ∧
        fw.evalF32 exactOps nm = some (skySolution.value.eval (skyEnv nm)) := by
  refine ⟨_, _, rfl, rfl, fun nm => ⟨?_, ?_⟩⟩
  · rw [rustFnOf_evalF32 "rayleigh" "wavelength_nm" skyFinite _ rfl, FExpr.evalF32_exact,
      sky_lower_real]
  · rw [wgslFnOf_evalF32 "rayleigh" "wavelength_nm" skyFinite _ rfl, FExpr.evalF32_exact,
      sky_lower_real]

end DeriveRayleigh
