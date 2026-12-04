import Evidentc

/-!
# Forward-mode differentiation with dual numbers: definitions

Lean core and the shared evidentc library only (no mathlib), so the generator compiles none.

* `Expr`: expressions in one variable, with natural-number constants, `+`, `-`, `*` and `/`.
* `Arith α`: the five operations on a carrier `α`, with no laws. `Expr.eval A x e` is the value
  of `e` at `x` in `A`. The carriers used are a field (`ForwardDual.Arith.field`, in the proofs),
  binary32 values behind an interface (`Arith.ofOps`) and expressions of the IR
  (`Arith.fexpr`, which builds the expression instead of computing it).
* `Dual α`: a value and a tangent. `Arith.dual A` is the arithmetic of dual numbers over `A`:
  the sum, difference, product and quotient rules, with every operation of `A` written once
  where the rule has it and nothing simplified. The dual evaluation of `e` is
  `e.eval A.dual ⟨x, dx⟩`.
* `Expr.D`: the symbolic derivative, defined by recursion on the expression, without dual
  numbers.
* `valueProgram e` and `tangentProgram e`: the `f32` programs of the IR whose results are the
  two components of the dual evaluation of `e` over `Arith.fexpr`, at the dual number of the
  parameters `x` and `dx`. `valueProgram_evalWith` and `tangentProgram_evalWith`: over every
  binary32 interface they return the components of the dual evaluation over that interface.

Searched before defining (this repository's `Evidentc/` and `experiments/`, for `dual`, `Dual`,
`derivative`, `deriv`, `tangent`, `jvp`): no dual numbers or derivative of an expression exist
here; `Ir.FExpr` is reused as the target, and its semantics, checks and lowerings as they are.
mathlib (v4.19.0) has `DualNumber` (`Mathlib/Algebra/DualNumber.lean`, `TrivSqZeroExt R R`), an
algebra with ring instances and no division; `Dual` here is a pair of operations over a carrier
without laws, so that it also runs over binary32 and over IR expressions, where no ring exists.
-/

namespace ForwardDual

open Evidentc Evidentc.Ir

/-- An expression in one variable. -/
inductive Expr where
  /-- The natural number `n`. -/
  | const (n : Nat)
  /-- The variable. -/
  | var
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  deriving Repr, DecidableEq

/-- The operations of an expression on a carrier. No laws are required. -/
structure Arith (α : Type) where
  nat : Nat → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α

/-- The value of an expression at `x`. -/
def Expr.eval {α : Type} (A : Arith α) (x : α) : Expr → α
  | .const n => A.nat n
  | .var => x
  | .add a b => A.add (a.eval A x) (b.eval A x)
  | .sub a b => A.sub (a.eval A x) (b.eval A x)
  | .mul a b => A.mul (a.eval A x) (b.eval A x)
  | .div a b => A.div (a.eval A x) (b.eval A x)

/-- The symbolic derivative: the sum, difference, product and quotient rules. -/
def Expr.D : Expr → Expr
  | .const _ => .const 0
  | .var => .const 1
  | .add a b => .add a.D b.D
  | .sub a b => .sub a.D b.D
  | .mul a b => .add (.mul a.D b) (.mul a b.D)
  | .div a b => .div (.sub (.mul a.D b) (.mul a b.D)) (.mul b b)

/-- A dual number: a value and a tangent. -/
structure Dual (α : Type) where
  val : α
  tan : α
  deriving Repr, DecidableEq

/-- The arithmetic of dual numbers over `A`. A constant has tangent `0`. -/
def Arith.dual {α : Type} (A : Arith α) : Arith (Dual α) where
  nat n := ⟨A.nat n, A.nat 0⟩
  add a b := ⟨A.add a.val b.val, A.add a.tan b.tan⟩
  sub a b := ⟨A.sub a.val b.val, A.sub a.tan b.tan⟩
  mul a b := ⟨A.mul a.val b.val, A.add (A.mul a.tan b.val) (A.mul a.val b.tan)⟩
  div a b := ⟨A.div a.val b.val,
    A.div (A.sub (A.mul a.tan b.val) (A.mul a.val b.tan)) (A.mul b.val b.val)⟩

/-- The value component of the dual evaluation is the plain evaluation, in every arithmetic. -/
theorem Expr.eval_dual_val {α : Type} (A : Arith α) (x : Dual α) :
    ∀ e : Expr, (e.eval A.dual x).val = e.eval A x.val
  | .const _ => rfl
  | .var => rfl
  | .add a b => by
    show A.add (a.eval A.dual x).val (b.eval A.dual x).val = _
    rw [a.eval_dual_val A x, b.eval_dual_val A x]; rfl
  | .sub a b => by
    show A.sub (a.eval A.dual x).val (b.eval A.dual x).val = _
    rw [a.eval_dual_val A x, b.eval_dual_val A x]; rfl
  | .mul a b => by
    show A.mul (a.eval A.dual x).val (b.eval A.dual x).val = _
    rw [a.eval_dual_val A x, b.eval_dual_val A x]; rfl
  | .div a b => by
    show A.div (a.eval A.dual x).val (b.eval A.dual x).val = _
    rw [a.eval_dual_val A x, b.eval_dual_val A x]; rfl

/-- The arithmetic that builds `f32` expressions of the IR. The constant `n` is the decimal
literal `n`. -/
def Arith.fexpr : Arith FExpr where
  nat n := .lit n 0
  add := .add
  sub := .sub
  mul := .mul
  div := .div

/-- The arithmetic of a binary32 interface. The constant `n` is the decimal literal `n`
converted once. -/
def Arith.ofOps {F : Type} (ops : Binary32Ops F) : Arith F where
  nat n := ops.ofDecimal n 0
  add := ops.add
  sub := ops.sub
  mul := ops.mul
  div := ops.div

/-- The dual number of the parameters `x` (the point) and `dx` (the tangent seed). -/
def seed : Dual FExpr := ⟨.var "x", .var "dx"⟩

/-- The dual evaluation of `e` as IR expressions of `x` and `dx`. -/
def Expr.lower (e : Expr) : Dual FExpr := e.eval Arith.fexpr.dual seed

/-- `value(x)`: the value component. -/
def valueProgram (e : Expr) : F32Program where
  params := [("x", .f32)]
  body := []
  decls := []
  result := e.lower.val

/-- `tangent(x, dx)`: the tangent component. -/
def tangentProgram (e : Expr) : F32Program where
  params := [("x", .f32), ("dx", .f32)]
  body := []
  decls := []
  result := e.lower.tan

theorem Expr.lower_add (a b : Expr) :
    (Expr.add a b).lower = ⟨.add a.lower.val b.lower.val, .add a.lower.tan b.lower.tan⟩ := rfl

theorem Expr.eval_ofOps_add {F : Type} (ops : Binary32Ops F) (x : F) (a b : Expr) :
    (Expr.add a b).eval (Arith.ofOps ops) x =
      ops.add (a.eval (Arith.ofOps ops) x) (b.eval (Arith.ofOps ops) x) := rfl

theorem Expr.eval_dual_ofOps_add_tan {F : Type} (ops : Binary32Ops F) (d : Dual F) (a b : Expr) :
    ((Expr.add a b).eval (Arith.ofOps ops).dual d).tan =
      ops.add (a.eval (Arith.ofOps ops).dual d).tan (b.eval (Arith.ofOps ops).dual d).tan := rfl

theorem Expr.lower_sub (a b : Expr) :
    (Expr.sub a b).lower = ⟨.sub a.lower.val b.lower.val, .sub a.lower.tan b.lower.tan⟩ := rfl

theorem Expr.eval_ofOps_sub {F : Type} (ops : Binary32Ops F) (x : F) (a b : Expr) :
    (Expr.sub a b).eval (Arith.ofOps ops) x =
      ops.sub (a.eval (Arith.ofOps ops) x) (b.eval (Arith.ofOps ops) x) := rfl

theorem Expr.eval_dual_ofOps_sub_tan {F : Type} (ops : Binary32Ops F) (d : Dual F) (a b : Expr) :
    ((Expr.sub a b).eval (Arith.ofOps ops).dual d).tan =
      ops.sub (a.eval (Arith.ofOps ops).dual d).tan (b.eval (Arith.ofOps ops).dual d).tan := rfl

theorem Expr.lower_mul (a b : Expr) :
    (Expr.mul a b).lower = ⟨.mul a.lower.val b.lower.val, .add (.mul a.lower.tan b.lower.val) (.mul a.lower.val b.lower.tan)⟩ := rfl

theorem Expr.eval_ofOps_mul {F : Type} (ops : Binary32Ops F) (x : F) (a b : Expr) :
    (Expr.mul a b).eval (Arith.ofOps ops) x =
      ops.mul (a.eval (Arith.ofOps ops) x) (b.eval (Arith.ofOps ops) x) := rfl

theorem Expr.eval_dual_ofOps_mul_tan {F : Type} (ops : Binary32Ops F) (d : Dual F) (a b : Expr) :
    ((Expr.mul a b).eval (Arith.ofOps ops).dual d).tan =
      ops.add (ops.mul (a.eval (Arith.ofOps ops).dual d).tan (b.eval (Arith.ofOps ops).dual d).val) (ops.mul (a.eval (Arith.ofOps ops).dual d).val (b.eval (Arith.ofOps ops).dual d).tan) := rfl

theorem Expr.lower_div (a b : Expr) :
    (Expr.div a b).lower = ⟨.div a.lower.val b.lower.val, .div (.sub (.mul a.lower.tan b.lower.val) (.mul a.lower.val b.lower.tan)) (.mul b.lower.val b.lower.val)⟩ := rfl

theorem Expr.eval_ofOps_div {F : Type} (ops : Binary32Ops F) (x : F) (a b : Expr) :
    (Expr.div a b).eval (Arith.ofOps ops) x =
      ops.div (a.eval (Arith.ofOps ops) x) (b.eval (Arith.ofOps ops) x) := rfl

theorem Expr.eval_dual_ofOps_div_tan {F : Type} (ops : Binary32Ops F) (d : Dual F) (a b : Expr) :
    ((Expr.div a b).eval (Arith.ofOps ops).dual d).tan =
      ops.div (ops.sub (ops.mul (a.eval (Arith.ofOps ops).dual d).tan (b.eval (Arith.ofOps ops).dual d).val) (ops.mul (a.eval (Arith.ofOps ops).dual d).val (b.eval (Arith.ofOps ops).dual d).tan)) (ops.mul (b.eval (Arith.ofOps ops).dual d).val (b.eval (Arith.ofOps ops).dual d).val) := rfl

/-- Evaluating the IR expression of the value component gives the plain evaluation over the
binary32 interface. -/
theorem Expr.lower_val_evalWith {F : Type} (ops : Binary32Ops F) (env : Env)
    (fenv : List (String × F)) (x : F) (hx : fenv.lookup "x" = some x) :
    ∀ e : Expr, e.lower.val.evalWith ops env fenv = some (e.eval (Arith.ofOps ops) x)
  | .const _ => rfl
  | .var => hx
  | .add a b => by
    simp [Expr.lower_add, Expr.eval_ofOps_add, FExpr.evalWith,
      a.lower_val_evalWith ops env fenv x hx, b.lower_val_evalWith ops env fenv x hx]
  | .sub a b => by
    simp [Expr.lower_sub, Expr.eval_ofOps_sub, FExpr.evalWith,
      a.lower_val_evalWith ops env fenv x hx, b.lower_val_evalWith ops env fenv x hx]
  | .mul a b => by
    simp [Expr.lower_mul, Expr.eval_ofOps_mul, FExpr.evalWith,
      a.lower_val_evalWith ops env fenv x hx, b.lower_val_evalWith ops env fenv x hx]
  | .div a b => by
    simp [Expr.lower_div, Expr.eval_ofOps_div, FExpr.evalWith,
      a.lower_val_evalWith ops env fenv x hx, b.lower_val_evalWith ops env fenv x hx]

/-- Evaluating the IR expression of the tangent component gives the tangent of the dual
evaluation over the binary32 interface: the generated expression is that dual-number
computation, operation by operation. -/
theorem Expr.lower_tan_evalWith {F : Type} (ops : Binary32Ops F) (env : Env)
    (fenv : List (String × F)) (x dx : F) (hx : fenv.lookup "x" = some x)
    (hdx : fenv.lookup "dx" = some dx) :
    ∀ e : Expr,
      e.lower.tan.evalWith ops env fenv = some (e.eval (Arith.ofOps ops).dual ⟨x, dx⟩).tan
  | .const _ => rfl
  | .var => hdx
  | .add a b => by
    simp [Expr.lower_add, Expr.eval_dual_ofOps_add_tan, FExpr.evalWith, Expr.eval_dual_val,
      a.lower_tan_evalWith ops env fenv x dx hx hdx, b.lower_tan_evalWith ops env fenv x dx hx hdx,
      a.lower_val_evalWith ops env fenv x hx, b.lower_val_evalWith ops env fenv x hx]
  | .sub a b => by
    simp [Expr.lower_sub, Expr.eval_dual_ofOps_sub_tan, FExpr.evalWith, Expr.eval_dual_val,
      a.lower_tan_evalWith ops env fenv x dx hx hdx, b.lower_tan_evalWith ops env fenv x dx hx hdx,
      a.lower_val_evalWith ops env fenv x hx, b.lower_val_evalWith ops env fenv x hx]
  | .mul a b => by
    simp [Expr.lower_mul, Expr.eval_dual_ofOps_mul_tan, FExpr.evalWith, Expr.eval_dual_val,
      a.lower_tan_evalWith ops env fenv x dx hx hdx, b.lower_tan_evalWith ops env fenv x dx hx hdx,
      a.lower_val_evalWith ops env fenv x hx, b.lower_val_evalWith ops env fenv x hx]
  | .div a b => by
    simp [Expr.lower_div, Expr.eval_dual_ofOps_div_tan, FExpr.evalWith, Expr.eval_dual_val,
      a.lower_tan_evalWith ops env fenv x dx hx hdx, b.lower_tan_evalWith ops env fenv x dx hx hdx,
      a.lower_val_evalWith ops env fenv x hx, b.lower_val_evalWith ops env fenv x hx]

/-- `value(x)` returns the plain evaluation of `e` over the binary32 interface, on every
argument. -/
theorem valueProgram_evalWith {F : Type} (ops : Binary32Ops F) (e : Expr) (x : F) :
    (valueProgram e).evalWith ops [.inr x] = some (e.eval (Arith.ofOps ops) x) := by
  have h := e.lower_val_evalWith ops [] [("x", x)] x rfl
  simp [F32Program.evalWith, valueProgram, bindParams, execStmts, execFDecls, h]

/-- `tangent(x, dx)` returns the tangent of the dual evaluation of `e` at the dual number
`(x, dx)` over the binary32 interface, on every pair of arguments. -/
theorem tangentProgram_evalWith {F : Type} (ops : Binary32Ops F) (e : Expr) (x dx : F) :
    (tangentProgram e).evalWith ops [.inr x, .inr dx] =
      some (e.eval (Arith.ofOps ops).dual ⟨x, dx⟩).tan := by
  have h := e.lower_tan_evalWith ops [] [("x", x), ("dx", dx)] x dx rfl rfl
  simp [F32Program.evalWith, tangentProgram, bindParams, execStmts, execFDecls, h]

/-! ## The two examples -/

/-- `x³ - 2x + 1`, written `x * x * x - 2 * x + 1`. -/
def poly : Expr := .add (.sub (.mul (.mul .var .var) .var) (.mul (.const 2) .var)) (.const 1)

/-- `x / (x² - 1)`, with poles at `1` and `-1`. -/
def ratio : Expr := .div .var (.sub (.mul .var .var) (.const 1))

/-- The emitted functions: name and program. -/
def programs : List (String × F32Program) :=
  [("poly_value", valueProgram poly), ("poly_tangent", tangentProgram poly),
   ("ratio_value", valueProgram ratio), ("ratio_tangent", tangentProgram ratio)]

theorem programs_checked : programs.all (·.2.checked) = true := by decide

/-- The Rust AST of a checked program returns what the program returns, over every binary32
interface and on every list of arguments. -/
theorem rust_evalF32 {F : Type} (ops : Binary32Ops F) (name : String) (p : F32Program)
    (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) :
    (p.toRust name).evalF32 ops args = p.evalWith ops args :=
  p.toRust?_eval ops name _ (by unfold F32Program.toRust?; rw [if_pos h]) args

/-- The WGSL AST of a checked program returns what the program returns, over every binary32
interface and on every list of arguments. -/
theorem wgsl_evalF32 {F : Type} (ops : Binary32Ops F) (name : String) (p : F32Program)
    (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) :
    (p.toWgsl name).evalF32 ops args = p.evalWith ops args :=
  p.toWgsl?_eval ops name _ (by unfold F32Program.toWgsl?; rw [if_pos h]) args

/-- The emitted functions compute the dual evaluation: over every binary32 interface and on
every argument, the Rust and the WGSL AST of each element of `programs` return the component
of the dual evaluation that the element is named after, the plain evaluation of the expression
at `x` for a value function and the tangent of its dual evaluation at `(x, dx)` for a tangent
function. Composes `rust_evalF32`, `wgsl_evalF32`, `programs_checked`, `valueProgram_evalWith`
and `tangentProgram_evalWith`. -/
theorem programs_emitted {F : Type} (ops : Binary32Ops F) (x dx : F) :
    programs = [("poly_value", valueProgram poly), ("poly_tangent", tangentProgram poly),
      ("ratio_value", valueProgram ratio), ("ratio_tangent", tangentProgram ratio)] ∧
    (∀ e ∈ [poly, ratio], ∀ name, (name, valueProgram e) ∈ programs →
      ((valueProgram e).toRust name).evalF32 ops [.inr x] =
        some (e.eval (Arith.ofOps ops) x) ∧
      ((valueProgram e).toWgsl name).evalF32 ops [.inr x] =
        some (e.eval (Arith.ofOps ops) x)) ∧
    (∀ e ∈ [poly, ratio], ∀ name, (name, tangentProgram e) ∈ programs →
      ((tangentProgram e).toRust name).evalF32 ops [.inr x, .inr dx] =
        some (e.eval (Arith.ofOps ops).dual ⟨x, dx⟩).tan ∧
      ((tangentProgram e).toWgsl name).evalF32 ops [.inr x, .inr dx] =
        some (e.eval (Arith.ofOps ops).dual ⟨x, dx⟩).tan) := by
  have hc : ∀ np ∈ programs, np.2.checked = true := List.all_eq_true.mp programs_checked
  refine ⟨rfl, fun e _ name hm => ?_, fun e _ name hm => ?_⟩
  · have h := hc _ hm
    exact ⟨(rust_evalF32 ops name _ h _).trans (valueProgram_evalWith ops e x),
      (wgsl_evalF32 ops name _ h _).trans (valueProgram_evalWith ops e x)⟩
  · have h := hc _ hm
    exact ⟨(rust_evalF32 ops name _ h _).trans (tangentProgram_evalWith ops e x dx),
      (wgsl_evalF32 ops name _ h _).trans (tangentProgram_evalWith ops e x dx)⟩

/-- The hypotheses of `programs_emitted` hold for each of the four functions. -/
theorem programs_emitted_members :
    ("poly_value", valueProgram poly) ∈ programs ∧ ("ratio_value", valueProgram ratio) ∈ programs ∧
    ("poly_tangent", tangentProgram poly) ∈ programs ∧
    ("ratio_tangent", tangentProgram ratio) ∈ programs := by
  simp [programs]

end ForwardDual
