import DeriveRayleigh.Model

/-!
# Lowering the derived formula to an f32 expression

Choices made here belong to the lowering stage, not to the author's relation:
* binding: `λ` is supplied as `wavelength_nm / 1000.0`, `k` as the literal `0.00124062`;
* `x ^ 4` is computed as `(x * x) * (x * x)` (square twice);
* the binding of `λ` is computed once: the generated code declares it as `lambda_um` and
  every occurrence reads that declaration (`skyShared`, used by the emitter); the squares are
  not shared here (the exact rewrite of the shared IR, applied by the emitter, computes
  `λ * λ` once, see `DeriveRayleigh.Emit`);
* literals are decimals `m / 10 ^ e`, emitted as decimal text and rounded to f32 by the
  target compiler.

`FExpr.evalReal` reads the finite expression over ℝ without rounding. It is used to
check that lowering preserves the real meaning; it says nothing about f32 error.
-/

namespace DeriveRayleigh

inductive FExpr where
  | input (name : String)
  /-- The decimal `m / 10 ^ e`, emitted with `e` digits after the decimal point. -/
  | lit (m e : ℕ)
  | mul (a b : FExpr)
  | div (a b : FExpr)
  | square (a : FExpr)
  deriving Repr, DecidableEq

noncomputable def FExpr.evalReal (x : ℝ) : FExpr → ℝ
  | .input _ => x
  | .lit m e => (m : ℝ) / 10 ^ e
  | .mul a b => a.evalReal x * b.evalReal x
  | .div a b => a.evalReal x / b.evalReal x
  | .square a => a.evalReal x * a.evalReal x

/-- Powers the lowering stage knows how to evaluate, and how. -/
def lowerPow (x : FExpr) : ℕ → Option FExpr
  | 1 => some x
  | 2 => some (.square x)
  | 4 => some (.square (.square x))
  | _ => none

def lower (b : Var → Option FExpr) : Expr → Option FExpr
  | .var v => b v
  | .mul x y => do pure (.mul (← lower b x) (← lower b y))
  | .div x y => do pure (.div (← lower b x) (← lower b y))
  | .pow x n => do lowerPow (← lower b x) n

/-- How the sky model's variables are supplied in generated code. -/
def skyBinding : Var → Option FExpr
  | .lam => some (.div (.input "wavelength_nm") (.lit 10000 1))
  | .k => some (.lit 124062 8)
  | .beta => none

def skyFinite : FExpr :=
  let um := FExpr.div (.input "wavelength_nm") (.lit 10000 1)
  .div (.lit 124062 8) (.square (.square um))

theorem sky_lower : lower skyBinding skySolution.value = some skyFinite := by
  rfl

/-- The subexpression that the generated code computes once: the binding of `λ`, declared
as `lambda_um`. -/
def skyShared : String × FExpr := ("lambda_um", .div (.input "wavelength_nm") (.lit 10000 1))

theorem skyShared_binding : skyBinding .lam = some skyShared.2 := rfl

/-- The real environment that the binding stands for. -/
noncomputable def skyEnv (nm : ℝ) : Var → ℝ
  | .lam => nm / 1000
  | .k => 0.00124062
  | .beta => 0

/-- Claim `lowering_preserves_real_semantics`: read over ℝ, the lowered expression is the
derived formula with `λ = nm / 1000` and `k = 0.00124062`. -/
theorem sky_lower_real (nm : ℝ) :
    skyFinite.evalReal nm = skySolution.value.eval (skyEnv nm) := by
  simp only [skyFinite, skySolution, FExpr.evalReal, Expr.eval, skyEnv]
  norm_num
  ring

end DeriveRayleigh
