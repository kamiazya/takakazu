import FailureExecutionKernels.Kernels
import Evidentc.Ir.WgslLower
import Evidentc.Ir.RustLower

/-!
# What the existing target ASTs establish

The expressions of the language built from variables, literals, wrapping `+` and `-`, `/` and the
eager `select` are expressions of evidentc's `u32` IR (`Ex.toIr`). The IR has lowerings to the
Rust and WGSL ASTs with proven evaluation theorems for expressions that pass `Ir.Expr.checked`
(`Ir.Expr.toRust_eval`, `Ir.Expr.toWgsl_eval`). `targets_agree` composes them with the analysis:
an expression that `safeE` accepts, from a state that meets the facts, and whose IR form is
checked, has one value in the strict semantics (and so under every policy), in the IR, in the
Rust AST and in the WGSL AST.

The eager `select` with a substituted divisor (`Kernels.safeDivisor`) is such an expression
(`subst_checked`). The `select` that hides a division by zero is not: the IR check refuses its
divisor (`eager_not_checked`), and both target ASTs give it no value at `b = 0`
(`eager_wgsl_none`, `eager_rust_none`), as their semantics give `/` by zero none and evaluate
every operand of WGSL's `select` and of Rust's `if`.

What is not reached: the Rust AST evaluates both branches of `if` (stricter than Rust, which
evaluates one), so the lazy conditional that guards a division, valid Rust, has no value in it
at `b = 0` (`lazy_rust_ast_none`); the checked `+`, array reads and stores, `len`, statements,
`fail` and loops have no lowering here. Their correspondence to Rust and WGSL is stated as
assumed in the README.
-/

namespace FailureExecutionKernels.Targets

open Evidentc Evidentc.Outcomes FailureOutcomes FailureExecution FailureExecutionKernels.Kernels

/-- The IR form of an expression, where it has one. -/
def Ex.toIr : Ex → Option Ir.Expr
  | .var x => some (.var x)
  | .lit v => some (.lit v)
  | .add a b => do pure (.add (← Ex.toIr a) (← Ex.toIr b))
  | .sub a b => do pure (.sub (← Ex.toIr a) (← Ex.toIr b))
  | .div a b => do pure (.div (← Ex.toIr a) (← Ex.toIr b))
  | .select op a b t f => do
    pure (.select op (← Ex.toIr a) (← Ex.toIr b) (← Ex.toIr t) (← Ex.toIr f))
  | .addC _ _ | .load _ _ | .len _ | .ite _ _ _ _ _ => none

/-- The variables as immutable IR bindings. -/
def irEnv (vars : List (String × U32)) : Ir.Env := vars.map fun p => (p.1, false, p.2)

theorem irEnv_lookup (vars : List (String × U32)) (x : String) :
    (Ir.Env.lookup (irEnv vars) x).map (·.2) = look vars x := by
  induction vars with
  | nil => rfl
  | cons p vars ih =>
    obtain ⟨m, v⟩ := p
    by_cases h : m = x <;> simp [irEnv, Ir.Env.lookup, look, h] at ih ⊢
    exact ih

/-- The strict value of an expression with an IR form is its IR value. -/
theorem toIr_eval (st : State) :
    ∀ (e : Ex) (e' : Ir.Expr) (v : U32), Ex.toIr e = some e' → e.eval Policy.strict st = .ok v →
      Ir.Expr.eval (irEnv st.vars) e' = some v
  | .var x, e', v, he, hv => by
    simp only [Ex.toIr, Option.some.injEq] at he
    subst he
    simp only [Ir.Expr.eval, irEnv_lookup]
    exact eval_var_inv hv
  | .lit w, e', v, he, hv => by
    simp only [Ex.toIr, Option.some.injEq] at he
    subst he
    simp only [Ex.eval, Except.ok.injEq] at hv
    subst hv
    rfl
  | .add a b, e', v, he, hv | .sub a b, e', v, he, hv | .div a b, e', v, he, hv => by
    simp only [Ex.toIr, bind, Option.bind, pure] at he
    cases ha' : Ex.toIr a <;> simp only [ha', reduceCtorEq] at he
    cases hb' : Ex.toIr b <;> simp only [hb', reduceCtorEq, Option.some.injEq] at he
    subst he
    simp only [Ex.eval, bind, Except.bind, pure, Except.pure] at hv
    cases ha : a.eval Policy.strict st <;> simp only [ha, reduceCtorEq] at hv
    cases hb : b.eval Policy.strict st <;> simp only [hb, reduceCtorEq] at hv
    rename_i x y
    simp only [Ir.Expr.eval, toIr_eval st a _ x ha' ha, toIr_eval st b _ y hb' hb,
      Option.bind_some, Option.pure_def, bind, pure]
    first
      | (simp only [Except.ok.injEq] at hv; subst hv; rfl)
      | (split at hv
         · simp [Policy.strict, throw, throwThe, MonadExceptOf.throw] at hv
         · simp only [Except.ok.injEq] at hv; subst hv; rfl)
  | .select op a b t f, e', v, he, hv => by
    simp only [Ex.toIr, bind, Option.bind, pure] at he
    cases ha' : Ex.toIr a <;> simp only [ha', reduceCtorEq] at he
    cases hb' : Ex.toIr b <;> simp only [hb', reduceCtorEq] at he
    cases ht' : Ex.toIr t <;> simp only [ht', reduceCtorEq] at he
    cases hf' : Ex.toIr f <;> simp only [hf', reduceCtorEq, Option.some.injEq] at he
    subst he
    simp only [Ex.eval, bind, Except.bind, pure, Except.pure] at hv
    cases ha : a.eval Policy.strict st <;> simp only [ha, reduceCtorEq] at hv
    cases hb : b.eval Policy.strict st <;> simp only [hb, reduceCtorEq] at hv
    cases ht : t.eval Policy.strict st <;> simp only [ht, reduceCtorEq] at hv
    cases hf : f.eval Policy.strict st <;> simp only [hf, reduceCtorEq, Except.ok.injEq] at hv
    rename_i x y vt vf
    simp only [Ir.Expr.eval, toIr_eval st a _ x ha' ha, toIr_eval st b _ y hb' hb,
      toIr_eval st t _ vt ht' ht, toIr_eval st f _ vf hf' hf, Option.bind_some, bind, pure,
      Option.pure_def]
    subst hv
    rfl
  | .addC _ _, _, _, he, _ | .load _ _, _, _, he, _ | .len _, _, _, he, _
  | .ite _ _ _ _ _, _, _, he, _ => by simp [Ex.toIr] at he

/-- An accepted expression with a checked IR form: one value under every policy, in the IR,
in the Rust AST and in the WGSL AST. -/
theorem targets_agree {F : List Fact} {st : State} {e : Ex} {e' : Ir.Expr} (hi : Inv F st)
    (hs : safeE F e = true) (he : Ex.toIr e = some e') (hc : e'.checked = true) :
    ∃ v, (∀ pol, e.eval pol st = .ok v) ∧ Ir.Expr.eval (irEnv st.vars) e' = some v ∧
      Rust.Expr.eval (irEnv st.vars) e'.toRust = some v ∧
      Wgsl.Expr.eval (irEnv st.vars) e'.toWgsl = some v := by
  obtain ⟨v, hv⟩ := eval_sound e hi hs
  have hir := toIr_eval st e e' v he hv
  exact ⟨v, fun pol => Ex.eval_strict pol st e v hv, hir,
    by rw [Ir.Expr.toRust_eval _ e' hc, hir], by rw [Ir.Expr.toWgsl_eval _ e' hc, hir]⟩

/-! ## The kernels -/

/-- The eager `select` with a substituted divisor, as an IR expression. -/
def substIr : Ir.Expr :=
  .select .eq (.var "b") (.lit 0) (.lit 0)
    (.div (.var "a") (.select .eq (.var "b") (.lit 0) (.lit 1) (.var "b")))

theorem subst_toIr : Ex.toIr substProg.result = some substIr := rfl

/-- The IR check admits it: its divisor is the substitution `select(b == 0, 1, b)`, which
`Ir.Expr.nonZero` proves non-zero. -/
theorem subst_checked : substIr.checked = true := by decide

/-- At every pair of arguments: one value under every policy, in the IR, the Rust AST and the
WGSL AST. -/
theorem subst_targets (a b : U32) :
    ∃ v, (∀ pol, substProg.result.eval pol ⟨[("a", a), ("b", b)], []⟩ = .ok v) ∧
      Ir.Expr.eval (irEnv [("a", a), ("b", b)]) substIr = some v ∧
      Rust.Expr.eval (irEnv [("a", a), ("b", b)]) substIr.toRust = some v ∧
      Wgsl.Expr.eval (irEnv [("a", a), ("b", b)]) substIr.toWgsl = some v := by
  have hi : Inv pre2 ⟨[("a", a), ("b", b)], []⟩ := host2 substProg rfl (a, b)
  exact targets_agree hi (by decide) subst_toIr subst_checked

/-- The `select` that hides a division by zero, as an IR expression. -/
def eagerIr : Ir.Expr :=
  .select .eq (.var "b") (.lit 0) (.lit 0) (.div (.var "a") (.var "b"))

/-- The IR check refuses it, as the analysis does. -/
theorem eager_not_checked : eagerIr.checked = false := by decide

/-- The WGSL AST gives `select(a / b, 0u, b == 0u)` no value at `b = 0`. -/
theorem eager_wgsl_none : Wgsl.Expr.eval (irEnv [("a", 5), ("b", 0)]) eagerIr.toWgsl = none := by
  rfl

/-- The Rust AST gives `if b == 0 { 0 } else { a / b }` no value at `b = 0`. -/
theorem eager_rust_none : Rust.Expr.eval (irEnv [("a", 5), ("b", 0)]) eagerIr.toRust = none := by
  rfl

/-- Rust evaluates only the chosen branch of `if`, but the Rust AST evaluates both: the lazy
guard (`Kernels.lazyProg`, accepted and defined at `b = 0`) has no value in the AST. The
existing AST cannot certify a lazy guard. -/
theorem lazy_rust_ast_none :
    Rust.Expr.eval (irEnv [("a", 5), ("b", 0)])
      (.ifElse .eq (.var "b") (.lit 0) (.lit 0) (.bin .div (.var "a") (.var "b"))) = none := by
  rfl

end FailureExecutionKernels.Targets
