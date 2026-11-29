import DeriveRayleigh.Model

/-!
# Lowering the derived formula to an f32 expression

Choices made here belong to the lowering stage, not to the author's relation:
* binding: `λ` is supplied as `wavelength_nm / 1000.0`, `k` as the literal `0.00124062`;
* `x ^ 4` is computed as `(x * x) * (x * x)` (square twice), with no sharing;
* literals are emitted as decimal text and rounded to f32 by the target compiler.

`FExpr.evalReal` reads the finite expression over ℝ without rounding. It is used to
check that lowering preserves the real meaning; it says nothing about f32 error.
-/

namespace DeriveRayleigh

inductive FExpr where
  | input (name : String)
  | lit (text : String) (value : ℚ)
  | mul (a b : FExpr)
  | div (a b : FExpr)
  | square (a : FExpr)
  deriving Repr

noncomputable def FExpr.evalReal (x : ℝ) : FExpr → ℝ
  | .input _ => x
  | .lit _ v => v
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
  | .lam => some (.div (.input "wavelength_nm") (.lit "1000.0" 1000))
  | .k => some (.lit "0.00124062" (124062 / 100000000))
  | .beta => none

def skyFinite : FExpr :=
  let um := FExpr.div (.input "wavelength_nm") (.lit "1000.0" 1000)
  .div (.lit "0.00124062" (124062 / 100000000)) (.square (.square um))

theorem sky_lower : lower skyBinding skySolution.value = some skyFinite := by
  rfl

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

/-- Emission matches the parenthesisation of the earlier hand-written generator, so outputs can be compared byte for byte. -/
def FExpr.emit : FExpr → String
  | .input n => n
  | .lit t _ => t
  | .mul a b => "(" ++ a.emit ++ ") * (" ++ b.emit ++ ")"
  | .div a b => "(" ++ a.emit ++ ") / (" ++ b.emit ++ ")"
  | .square a => "(" ++ a.emit ++ ") * (" ++ a.emit ++ ")"

end DeriveRayleigh
