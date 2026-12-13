import ForwardDual.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The dual evaluation computes the derivative, in exact arithmetic

Over a field `K` (`Arith.field K`: the field's `+`, `-`, `*`, `/` and the cast of a natural
number), by mathlib:

* `eval_dual_field`: the dual evaluation of `e` at `(x, t)` is
  `(e.eval x, t * e.D.eval x)`, for every `x` and `t`, in every field. This is an identity of
  the two recursions and holds at poles too, where it says nothing about a derivative.
* `hasDerivAt_eval`: over `ℝ`, where every denominator of `e` is nonzero at `x`
  (`Expr.DefinedAt`), the function `y ↦ e.eval y` has the derivative `e.D.eval x` at `x`
  (mathlib's `HasDerivAt`). `Expr.D` is defined without dual numbers and `HasDerivAt` without
  either, so this is the statement that the symbolic derivative is the analytic one.
* `dual_tan_hasDerivAt`, `dual_tan_eq_deriv`, `dual_val_eq`: hence the tangent of the dual
  evaluation at `(x, dx)` is `dx` times the analytic derivative, and its value is the value.
-/

namespace ForwardDual

/-- The arithmetic of a field. -/
def Arith.field (K : Type) [Field K] : Arith K where
  nat n := (n : K)
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)

section Field

variable {K : Type} [Field K]

@[simp] theorem Expr.eval_field_const (x : K) (n : Nat) :
    (Expr.const n).eval (Arith.field K) x = n := rfl
@[simp] theorem Expr.eval_field_var (x : K) : Expr.var.eval (Arith.field K) x = x := rfl
@[simp] theorem Expr.eval_field_add (x : K) (a b : Expr) :
    (Expr.add a b).eval (Arith.field K) x =
      a.eval (Arith.field K) x + b.eval (Arith.field K) x := rfl
@[simp] theorem Expr.eval_field_sub (x : K) (a b : Expr) :
    (Expr.sub a b).eval (Arith.field K) x =
      a.eval (Arith.field K) x - b.eval (Arith.field K) x := rfl
@[simp] theorem Expr.eval_field_mul (x : K) (a b : Expr) :
    (Expr.mul a b).eval (Arith.field K) x =
      a.eval (Arith.field K) x * b.eval (Arith.field K) x := rfl
@[simp] theorem Expr.eval_field_div (x : K) (a b : Expr) :
    (Expr.div a b).eval (Arith.field K) x =
      a.eval (Arith.field K) x / b.eval (Arith.field K) x := rfl

/-- Every denominator of `e` is nonzero at `x`. -/
def Expr.DefinedAt : Expr → K → Prop
  | .const _, _ => True
  | .var, _ => True
  | .add a b, x | .sub a b, x | .mul a b, x => a.DefinedAt x ∧ b.DefinedAt x
  | .div a b, x => a.DefinedAt x ∧ b.DefinedAt x ∧ b.eval (Arith.field K) x ≠ 0

/-- Forward mode in exact arithmetic: the dual evaluation at `(x, t)` is the value and `t`
times the value of the symbolic derivative. -/
theorem eval_dual_field (x t : K) :
    ∀ e : Expr, e.eval (Arith.field K).dual ⟨x, t⟩ =
      ⟨e.eval (Arith.field K) x, t * e.D.eval (Arith.field K) x⟩
  | .const n => by
    show (⟨(n : K), ((0 : Nat) : K)⟩ : Dual K) = ⟨(n : K), t * ((0 : Nat) : K)⟩
    simp
  | .var => by
    show (⟨x, t⟩ : Dual K) = ⟨x, t * ((1 : Nat) : K)⟩
    simp
  | .add a b => by
    show (⟨(a.eval (Arith.field K).dual ⟨x, t⟩).val + (b.eval (Arith.field K).dual ⟨x, t⟩).val,
      (a.eval (Arith.field K).dual ⟨x, t⟩).tan + (b.eval (Arith.field K).dual ⟨x, t⟩).tan⟩ :
        Dual K) = _
    rw [eval_dual_field x t a, eval_dual_field x t b]
    simp only [Expr.D, Expr.eval_field_add, mul_add]
  | .sub a b => by
    show (⟨(a.eval (Arith.field K).dual ⟨x, t⟩).val - (b.eval (Arith.field K).dual ⟨x, t⟩).val,
      (a.eval (Arith.field K).dual ⟨x, t⟩).tan - (b.eval (Arith.field K).dual ⟨x, t⟩).tan⟩ :
        Dual K) = _
    rw [eval_dual_field x t a, eval_dual_field x t b]
    simp only [Expr.D, Expr.eval_field_sub, mul_sub]
  | .mul a b => by
    show (⟨(a.eval (Arith.field K).dual ⟨x, t⟩).val * (b.eval (Arith.field K).dual ⟨x, t⟩).val,
      (a.eval (Arith.field K).dual ⟨x, t⟩).tan * (b.eval (Arith.field K).dual ⟨x, t⟩).val +
        (a.eval (Arith.field K).dual ⟨x, t⟩).val * (b.eval (Arith.field K).dual ⟨x, t⟩).tan⟩ :
        Dual K) = _
    rw [eval_dual_field x t a, eval_dual_field x t b]
    simp only [Expr.D, Expr.eval_field_add, Expr.eval_field_mul, Dual.mk.injEq, true_and]
    ring
  | .div a b => by
    show (⟨(a.eval (Arith.field K).dual ⟨x, t⟩).val / (b.eval (Arith.field K).dual ⟨x, t⟩).val,
      ((a.eval (Arith.field K).dual ⟨x, t⟩).tan * (b.eval (Arith.field K).dual ⟨x, t⟩).val -
        (a.eval (Arith.field K).dual ⟨x, t⟩).val * (b.eval (Arith.field K).dual ⟨x, t⟩).tan) /
        ((b.eval (Arith.field K).dual ⟨x, t⟩).val * (b.eval (Arith.field K).dual ⟨x, t⟩).val)⟩ :
        Dual K) = _
    rw [eval_dual_field x t a, eval_dual_field x t b]
    simp only [Expr.D, Expr.eval_field_sub, Expr.eval_field_mul, Expr.eval_field_div,
      Dual.mk.injEq, true_and]
    ring

end Field

/-- The symbolic derivative is the analytic derivative: where every denominator of `e` is
nonzero at `x`, the real function of `e` has the derivative `e.D.eval x` at `x`. -/
theorem hasDerivAt_eval :
    ∀ (e : Expr) (x : ℝ), e.DefinedAt x →
      HasDerivAt (fun y : ℝ => e.eval (Arith.field ℝ) y) (e.D.eval (Arith.field ℝ) x) x
  | .const n, x, _ => by
    simpa [Expr.D] using hasDerivAt_const x (n : ℝ)
  | .var, x, _ => by
    simpa [Expr.D] using! hasDerivAt_id x
  | .add a b, x, h => (hasDerivAt_eval a x h.1).add (hasDerivAt_eval b x h.2)
  | .sub a b, x, h => (hasDerivAt_eval a x h.1).sub (hasDerivAt_eval b x h.2)
  | .mul a b, x, h => (hasDerivAt_eval a x h.1).mul (hasDerivAt_eval b x h.2)
  | .div a b, x, h => by
    have hd := (hasDerivAt_eval a x h.1).div (hasDerivAt_eval b x h.2.1) h.2.2
    simpa [Expr.D, pow_two] using! hd

/-- The value component of the dual evaluation over `ℝ` is the value of the expression. -/
theorem dual_val_eq (e : Expr) (x dx : ℝ) :
    (e.eval (Arith.field ℝ).dual ⟨x, dx⟩).val = e.eval (Arith.field ℝ) x :=
  e.eval_dual_val _ _

/-- The tangent of the dual evaluation at `(x, 1)` is the analytic derivative at `x`, where
every denominator is nonzero. -/
theorem dual_tan_hasDerivAt (e : Expr) (x : ℝ) (h : e.DefinedAt x) :
    HasDerivAt (fun y : ℝ => e.eval (Arith.field ℝ) y)
      (e.eval (Arith.field ℝ).dual ⟨x, 1⟩).tan x := by
  rw [eval_dual_field, one_mul]
  exact hasDerivAt_eval e x h

/-- With a tangent seed `dx`, the tangent of the dual evaluation is `dx` times mathlib's
`deriv` of the real function of `e` at `x`, where every denominator is nonzero. -/
theorem dual_tan_eq_deriv (e : Expr) (x dx : ℝ) (h : e.DefinedAt x) :
    (e.eval (Arith.field ℝ).dual ⟨x, dx⟩).tan =
      dx * deriv (fun y : ℝ => e.eval (Arith.field ℝ) y) x := by
  rw [eval_dual_field, (hasDerivAt_eval e x h).deriv]

end ForwardDual
