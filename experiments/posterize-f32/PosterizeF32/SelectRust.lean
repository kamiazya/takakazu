import Evidentc.Ir.RustLower
import PosterizeF32.Select

/-!
# Rust lowering of the sibling IR

`SExpr.toRust` lowers a leaf by the library's lowering (`Evidentc.Ir.FExpr.toRust`) and a choice
`selectLt a b t f` to the `if` expression `if (a) < (b) { t } else { f }` of the library's Rust
AST (`Evidentc.Rust.Expr.ifElse`), which the library's printer prints. `SProgram.toRust` builds a
`Evidentc.Rust.F32FnDef` with no `u32` statements.

The library's `f32` semantics of the Rust AST gives no value to an `if` (`Rust.Expr.evalF32`).
`RustSel.evalF32` extends it, in this experiment, by one rule: `if a < b { t } else { f }` with
`f32` operands is `t` if `ops.lt a b` and `f` otherwise, given a value only when one of `a` and
`b` reads a variable (so that the literals it compares are inferred to be `f32` rather than
defaulting to `f64`); parentheses around such an `if` are read through; every other expression
has the library's value (in which an `if` nested inside an arithmetic operation has none, and
the lowering never makes one). Rust evaluates one of the two values; the semantics evaluates
both, and gives no value when one has none, which is stricter than Rust, never more permissive.

Assumed, not proven: with `ops = CmpOps.rne`, Rust's `<` on `f32` is IEEE 754 compareQuietLess
(`F32Cmp.lt`); see there. `SProgram.toRust?_eval` is proven over every interface `ops`.

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc

/-- The Rust expression of an `SExpr`. -/
def SExpr.toRust : SExpr → Rust.Expr
  | .leaf e => e.toRust
  | .selectLt a b t f => .ifElse .lt (.paren a.toRust) (.paren b.toRust) t.toRust f.toRust

/-- The Rust function of an `SProgram`: `let n: f32 = e;` for each declaration, then the result. -/
def SProgram.toRust (name : String) (p : SProgram) : Rust.F32FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toRust)
  body := []
  lets := p.decls.map fun (n, e) => (n, e.toRust)
  result := p.result.toRust

namespace RustSel

variable {F : Type} (ops : CmpOps F)

/-- The library's `f32` semantics of a Rust expression (`Rust.Expr.evalF32` over
`ops.toBinary32Ops`), extended by the `if` on `<` of `f32` operands. -/
def evalF32 (env : Rust.Env) (fenv : List (String × F)) : Rust.Expr → Option F
  | .ifElse .lt a b t f =>
    if a.hasVar || b.hasVar then do
      let x ← evalF32 env fenv a
      let y ← evalF32 env fenv b
      let vt ← evalF32 env fenv t
      let vf ← evalF32 env fenv f
      pure (if ops.lt x y then vt else vf)
    else none
  | .paren a => evalF32 env fenv a
  | e => Rust.Expr.evalF32 ops.toBinary32Ops env fenv e

/-- Run the bindings `let x: f32 = e;` with `evalF32`. -/
def execLets (env : Rust.Env) : List (String × Rust.Expr) → List (String × F) →
    Option (List (String × F))
  | [], fenv => some fenv
  | (n, e) :: ls, fenv => do execLets env ls ((n, ← evalF32 ops env fenv e) :: fenv)

/-- The value `f(args)` returns, as `Rust.F32FnDef.evalF32` with `evalF32` for the expressions. -/
def fnEval (f : Rust.F32FnDef) (args : List (BitVec 32 ⊕ F)) : Option F :=
  if (f.params.map (·.1)).Nodup then do
    let (env, fenv) ← Rust.bindParams f.params args
    let env ← Rust.execStmts env f.body
    let fenv ← execLets ops env f.lets fenv
    evalF32 ops env fenv f.result
  else none

/-- The expression is an `if`, possibly in parentheses. -/
def topIf : Rust.Expr → Bool
  | .ifElse .. => true
  | .paren a => topIf a
  | _ => false

/-- Where the expression is not an `if`, `evalF32` is the library's semantics. -/
theorem evalF32_of_not_topIf (env : Rust.Env) (fenv : List (String × F)) :
    ∀ e : Rust.Expr, topIf e = false →
      evalF32 ops env fenv e = Rust.Expr.evalF32 ops.toBinary32Ops env fenv e
  | .paren a, h => by
    simp only [topIf] at h
    simp only [evalF32, Rust.Expr.evalF32]
    exact evalF32_of_not_topIf env fenv a h
  | .ifElse .., h => by simp [topIf] at h
  | .var _, _ | .lit _, _ | .f32Lit _ _, _ | .bin _ _ _, _ | .method _ _ _, _ | .asF32 _, _
  | .sqrt _, _ | .trunc _, _ | .asU32 _, _ | .fromBits _, _ => rfl

theorem topIf_powSq_go (x : String) : ∀ fuel n,
    topIf (Ir.powSq.go (fun a b : Rust.Expr => .bin .mul (.paren a) (.paren b)) (.f32Lit 1 0)
      (.var x) fuel n) = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | _ + 1, 1 => rfl
  | _ + 1, _ + 2 => by simp only [Ir.powSq.go]; split <;> rfl

/-- The library's lowering of an `f32` expression is never an `if`. -/
theorem topIf_toRust : ∀ e : Ir.FExpr, topIf e.toRust = false
  | .pow x n => topIf_powSq_go x n n
  | .var _ | .lit _ _ | .add _ _ | .sub _ _ | .mul _ _ | .div _ _ | .ofU32 _ | .sqrt _
  | .trunc _ | .ofBits _ => rfl

end RustSel

/-- A lowered expression that reads a variable reads one in Rust. -/
theorem SExpr.hasVar_toRust : ∀ s : SExpr, s.hasVar = true → s.toRust.hasVar = true
  | .leaf e, h => Ir.FExpr.hasVar_toRust e h
  | .selectLt _ _ t f, h => by
    simp only [SExpr.hasVar, Bool.or_eq_true] at h
    simp only [SExpr.toRust, Rust.Expr.hasVar, Bool.or_eq_true]
    exact h.imp t.hasVar_toRust f.hasVar_toRust

/-- A checked expression, lowered, has the IR's value in the extended Rust semantics, over
every interface. -/
theorem SExpr.toRust_evalF32 {F : Type} (ops : CmpOps F) (env : Ir.Env)
    (fenv : List (String × F)) :
    ∀ s : SExpr, s.checked = true → RustSel.evalF32 ops env fenv s.toRust = s.evalWith ops env fenv
  | .leaf e, h => by
    simp only [SExpr.toRust, SExpr.evalWith]
    rw [RustSel.evalF32_of_not_topIf ops env fenv _ (RustSel.topIf_toRust e)]
    exact e.toRust_evalF32 ops.toBinary32Ops env fenv h
  | .selectLt a b t f, h => by
    simp only [SExpr.checked, Bool.and_eq_true, Bool.or_eq_true] at h
    have hv : ((Rust.Expr.paren a.toRust).hasVar || (Rust.Expr.paren b.toRust).hasVar) = true := by
      cases h.1.1.1.1 with
      | inl ha => simp [Rust.Expr.hasVar, a.hasVar_toRust ha]
      | inr hb => simp [Rust.Expr.hasVar, b.hasVar_toRust hb]
    simp only [SExpr.toRust, RustSel.evalF32, hv, if_true, SExpr.evalWith,
      a.toRust_evalF32 ops env fenv h.1.1.1.2, b.toRust_evalF32 ops env fenv h.1.1.2,
      t.toRust_evalF32 ops env fenv h.1.2, f.toRust_evalF32 ops env fenv h.2]

/-- The bindings lowered from checked declarations bind what the declarations bind. -/
theorem execSDecls_toRust {F : Type} (ops : CmpOps F) (env : Ir.Env) :
    ∀ (ds : List (String × SExpr)), (∀ d ∈ ds, d.2.checked = true) →
      ∀ fenv : List (String × F),
        RustSel.execLets ops env (ds.map fun (n, e) => (n, e.toRust)) fenv =
          execSDecls ops env ds fenv
  | [], _, _ => rfl
  | (n, e) :: ds, h, fenv => by
    simp only [List.map_cons, RustSel.execLets, execSDecls,
      e.toRust_evalF32 ops env fenv (h (n, e) (List.mem_cons_self ..))]
    cases SExpr.evalWith ops env fenv e with
    | none => rfl
    | some x => exact execSDecls_toRust ops env ds (fun d hd => h d (List.mem_cons_of_mem _ hd)) _

/-- For every checked program, every interface `ops` and every list of arguments, the Rust AST
in the extended semantics returns what the program returns over `ops`. -/
theorem SProgram.toRust_evalF32 {F : Type} (ops : CmpOps F) (name : String) (p : SProgram)
    (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) :
    RustSel.fnEval ops (p.toRust name) args = p.evalWith ops args := by
  simp only [RustSel.fnEval, SProgram.evalWith, SProgram.toRust, List.map_map]
  have hn : List.map ((·.1) ∘ fun (x : String × Ir.Ty) => (x.1, x.2.toRust)) p.params =
      p.params.map (·.1) := rfl
  rw [hn, Ir.bindParams_toRust]
  split
  · cases Ir.bindParams p.params args with
    | none => rfl
    | some ef =>
      show (RustSel.execLets ops ef.1 _ ef.2 >>= _) = (execSDecls ops ef.1 p.decls ef.2 >>= _)
      rw [execSDecls_toRust ops ef.1 _ (SProgram.checked_decls h)]
      cases execSDecls ops ef.1 p.decls ef.2 with
      | none => rfl
      | some fenv => exact p.result.toRust_evalF32 ops ef.1 fenv (SProgram.checked_result h)
  · rfl

/-- The checked lowering: refuses a program that is not `SProgram.checked`. -/
def SProgram.toRust? (name : String) (p : SProgram) : Except String Rust.F32FnDef :=
  if p.checked then .ok (p.toRust name) else .error SProgram.uncheckedMessage

/-- Whenever the checked lowering succeeds, the Rust AST returns what the program returns, over
every interface and on every list of arguments. -/
theorem SProgram.toRust?_eval {F : Type} (ops : CmpOps F) (name : String) (p : SProgram)
    (f : Rust.F32FnDef) (hf : p.toRust? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    RustSel.fnEval ops f args = p.evalWith ops args := by
  unfold SProgram.toRust? at hf
  split at hf
  · next h =>
    cases hf
    exact p.toRust_evalF32 ops name h args
  · cases hf

-- `min`, `max` and `clamp` print as the comparison and the choice that define them, not as
-- `f32::min`, `f32::max` or `f32::clamp`, whose results on a NaN differ.
#guard (SExpr.min (.leaf (.var "x")) (.leaf (.lit 0 0))).toRust.print = "if (0.) < (x) { 0. } else { x }"
#guard (SExpr.max (.leaf (.var "x")) (.leaf (.lit 0 0))).toRust.print = "if (x) < (0.) { 0. } else { x }"
#guard (SExpr.clamp (.leaf (.var "x")) (.leaf (.lit 0 0)) (.leaf (.lit 1 0))).toRust.print =
  "if (1.) < (x) { 1. } else { if (x) < (0.) { 0. } else { x } }"
-- A comparison of two literals is refused by the check, and has no value in the semantics.
#guard (SProgram.mk [("x", .f32)] [] (.selectLt (.leaf (.lit 0 0)) (.leaf (.lit 1 0))
  (.leaf (.var "x")) (.leaf (.var "x")))).toRust? "f" matches .error _
#guard RustSel.evalF32 CmpOps.rne [] [("x", 0)]
  (.ifElse .lt (.f32Lit 0 0) (.f32Lit 1 0) (.var "x") (.var "x")) = none

end PosterizeF32
