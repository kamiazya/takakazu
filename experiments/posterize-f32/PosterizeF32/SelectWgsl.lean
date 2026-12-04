import Evidentc.Ir.WgslLower
import PosterizeF32.Select

/-!
# WGSL lowering of the sibling IR

`SExpr.toWgsl` lowers a leaf by the library's lowering (`Evidentc.Ir.FExpr.toWgsl`) and a choice
`selectLt a b t f` to `select(f, t, (a) < (b))` of the library's WGSL AST
(`Evidentc.Wgsl.Expr.select`), which the library's printer prints. `SProgram.toWgsl` builds a
`Evidentc.Wgsl.F32FnDef` with no `u32` statements.

The library's `f32` semantics of the WGSL AST gives no value to a `select` (`Wgsl.Expr.evalF32`).
`WgslSel.evalF32` extends it, in this experiment, by one rule: `select(f, t, a < b)` with `f32`
operands is `t` if `ops.lt a b` and `f` otherwise (§ 17.3.3 select, § 8.9 Comparison
Expressions: `<` on `f32` compares the values), given a value only when one of `a` and `b` reads
a variable, so that the comparison is not a const-expression, which would compare
`AbstractFloat` (binary64) values before the shader runs; the `select` then has an argument that
is not a const-expression, so its literal arguments are converted to `f32` (§ 6.1.3 Overload
Resolution). Parentheses around such a `select` are read through; every other expression has the
library's value.

`select` evaluates both of its values (it is a function call, and every argument of a call is
evaluated), and so does the semantics. Under the Finite Math Assumption (§ 15.7.2) an overflow or
a NaN in either value, chosen or not, lets the implementation treat the result as an
indeterminate value, so a `select` does not guard against an unchosen value that overflows or is
a NaN; code that relies on choosing away such a value is outside what the semantics describes on
WGSL. In posterize the two values of each choice are `x`, `0`, `1` or the declaration `m`, which
compute nothing, so this does not arise.

What WGSL guarantees of the result: on finite operands, `<` and `select` round nothing, so the
result equals the model's (`CmpOps.rne`) apart from the flushing of subnormals and the sign of
zero (§ 15.7.2): a subnormal operand may be flushed to zero, which can change a comparison
(`-1e-45 < 0` is true, and false once `-1e-45` is flushed), and the sign of a zero may be ignored.
Where an operand of `<` is a NaN or an infinity, the operand may be an indeterminate value under
the Finite Math Assumption, and so may the comparison. WGSL's built-in `min`, `max` and `clamp`
are not used: § 17.5.42 and § 17.5.41 define `min(e1, e2)` as `e2` if `e2 < e1` and `e1`
otherwise, and `max(e1, e2)` as `e2` if `e1 < e2` and `e1` otherwise, but either may return
either value when both are subnormal, and the note of § 15.7.2 warns that they "may not return
the expected result due to optimizations about the presence of NaNs and infinities"; § 17.5.10
lets `clamp(e, low, high)` on floating-point types be either `min(max(e, low), high)` or the
median of the three values, which differ when `low > high`.

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc

/-- The WGSL expression of an `SExpr`. -/
def SExpr.toWgsl : SExpr → Wgsl.Expr
  | .leaf e => e.toWgsl
  | .selectLt a b t f => .select .lt (.paren a.toWgsl) (.paren b.toWgsl) t.toWgsl f.toWgsl

/-- The WGSL function of an `SProgram`: `let n: f32 = e;` for each declaration, then the result. -/
def SProgram.toWgsl (name : String) (p : SProgram) : Wgsl.F32FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toWgsl)
  body := []
  lets := p.decls.map fun (n, e) => (n, e.toWgsl)
  result := p.result.toWgsl

namespace WgslSel

variable {F : Type} (ops : CmpOps F)

/-- The library's `f32` semantics of a WGSL expression (`Wgsl.Expr.evalF32` over
`ops.toBinary32Ops`), extended by the `select` on `<` of `f32` operands. -/
def evalF32 (env : Wgsl.Env) (fenv : List (String × F)) : Wgsl.Expr → Option F
  | .select .lt a b t f =>
    if a.hasVar || b.hasVar then do
      let x ← evalF32 env fenv a
      let y ← evalF32 env fenv b
      let vt ← evalF32 env fenv t
      let vf ← evalF32 env fenv f
      pure (if ops.lt x y then vt else vf)
    else none
  | .paren a => evalF32 env fenv a
  | e => Wgsl.Expr.evalF32 ops.toBinary32Ops env fenv e

/-- Run the declarations `let x: f32 = e;` with `evalF32`. -/
def execLets (env : Wgsl.Env) : List (String × Wgsl.Expr) → List (String × F) →
    Option (List (String × F))
  | [], fenv => some fenv
  | (n, e) :: ls, fenv => do execLets env ls ((n, ← evalF32 ops env fenv e) :: fenv)

/-- The value `f(args)` returns, as `Wgsl.F32FnDef.evalF32` with `evalF32` for the expressions. -/
def fnEval (f : Wgsl.F32FnDef) (args : List (BitVec 32 ⊕ F)) : Option F :=
  if (f.params.map (·.1)).Nodup then do
    let (env, fenv) ← Wgsl.bindParams f.params args
    let env ← Wgsl.execStmts env f.body
    let fenv ← execLets ops env f.lets fenv
    evalF32 ops env fenv f.result
  else none

/-- The expression is a `select`, possibly in parentheses. -/
def topIf : Wgsl.Expr → Bool
  | .select .. => true
  | .paren a => topIf a
  | _ => false

/-- Where the expression is not a `select`, `evalF32` is the library's semantics. -/
theorem evalF32_of_not_topIf (env : Wgsl.Env) (fenv : List (String × F)) :
    ∀ e : Wgsl.Expr, topIf e = false →
      evalF32 ops env fenv e = Wgsl.Expr.evalF32 ops.toBinary32Ops env fenv e
  | .paren a, h => by
    simp only [topIf] at h
    simp only [evalF32, Wgsl.Expr.evalF32]
    exact evalF32_of_not_topIf env fenv a h
  | .select .., h => by simp [topIf] at h
  | .var _, _ | .lit _, _ | .f32Lit _ _, _ | .bin _ _ _, _ | .f32Of _, _
  | .sqrt _, _ | .trunc _, _ | .u32Of _, _ | .bitcastF32 _, _ => rfl

theorem topIf_powSq_go (x : String) : ∀ fuel n,
    topIf (Ir.powSq.go (fun a b : Wgsl.Expr => .bin .mul (.paren a) (.paren b)) (.f32Lit 1 0)
      (.var x) fuel n) = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | _ + 1, 1 => rfl
  | _ + 1, _ + 2 => by simp only [Ir.powSq.go]; split <;> rfl

/-- The library's lowering of an `f32` expression is never a `select`. -/
theorem topIf_toWgsl : ∀ e : Ir.FExpr, topIf e.toWgsl = false
  | .pow x n => topIf_powSq_go x n n
  | .var _ | .lit _ _ | .add _ _ | .sub _ _ | .mul _ _ | .div _ _ | .ofU32 _ | .sqrt _
  | .trunc _ | .ofBits _ => rfl

end WgslSel

/-- A lowered expression that reads a variable reads one in WGSL. -/
theorem SExpr.hasVar_toWgsl : ∀ s : SExpr, s.hasVar = true → s.toWgsl.hasVar = true
  | .leaf e, h => Ir.FExpr.hasVar_toWgsl e h
  | .selectLt _ _ t f, h => by
    simp only [SExpr.hasVar, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [SExpr.toWgsl, Wgsl.Expr.hasVar, t.hasVar_toWgsl h]
    · simp [SExpr.toWgsl, Wgsl.Expr.hasVar, f.hasVar_toWgsl h]

/-- A checked expression, lowered, has the IR's value in the extended WGSL semantics, over
every interface. -/
theorem SExpr.toWgsl_evalF32 {F : Type} (ops : CmpOps F) (env : Ir.Env)
    (fenv : List (String × F)) :
    ∀ s : SExpr, s.checked = true → WgslSel.evalF32 ops env fenv s.toWgsl = s.evalWith ops env fenv
  | .leaf e, h => by
    simp only [SExpr.toWgsl, SExpr.evalWith]
    rw [WgslSel.evalF32_of_not_topIf ops env fenv _ (WgslSel.topIf_toWgsl e)]
    exact e.toWgsl_evalF32 ops.toBinary32Ops env fenv h
  | .selectLt a b t f, h => by
    simp only [SExpr.checked, Bool.and_eq_true, Bool.or_eq_true] at h
    have hv : ((Wgsl.Expr.paren a.toWgsl).hasVar || (Wgsl.Expr.paren b.toWgsl).hasVar) = true := by
      cases h.1.1.1.1 with
      | inl ha => simp [Wgsl.Expr.hasVar, a.hasVar_toWgsl ha]
      | inr hb => simp [Wgsl.Expr.hasVar, b.hasVar_toWgsl hb]
    simp only [SExpr.toWgsl, WgslSel.evalF32, hv, if_true, SExpr.evalWith,
      a.toWgsl_evalF32 ops env fenv h.1.1.1.2, b.toWgsl_evalF32 ops env fenv h.1.1.2,
      t.toWgsl_evalF32 ops env fenv h.1.2, f.toWgsl_evalF32 ops env fenv h.2]

/-- The bindings lowered from checked declarations bind what the declarations bind. -/
theorem execSDecls_toWgsl {F : Type} (ops : CmpOps F) (env : Ir.Env) :
    ∀ (ds : List (String × SExpr)), (∀ d ∈ ds, d.2.checked = true) →
      ∀ fenv : List (String × F),
        WgslSel.execLets ops env (ds.map fun (n, e) => (n, e.toWgsl)) fenv =
          execSDecls ops env ds fenv
  | [], _, _ => rfl
  | (n, e) :: ds, h, fenv => by
    simp only [List.map_cons, WgslSel.execLets, execSDecls,
      e.toWgsl_evalF32 ops env fenv (h (n, e) (List.mem_cons_self ..))]
    cases SExpr.evalWith ops env fenv e with
    | none => rfl
    | some x => exact execSDecls_toWgsl ops env ds (fun d hd => h d (List.mem_cons_of_mem _ hd)) _

/-- For every checked program, every interface `ops` and every list of arguments, the WGSL AST
in the extended semantics returns what the program returns over `ops`. -/
theorem SProgram.toWgsl_evalF32 {F : Type} (ops : CmpOps F) (name : String) (p : SProgram)
    (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) :
    WgslSel.fnEval ops (p.toWgsl name) args = p.evalWith ops args := by
  simp only [WgslSel.fnEval, SProgram.evalWith, SProgram.toWgsl, List.map_map]
  have hn : List.map ((·.1) ∘ fun (x : String × Ir.Ty) => (x.1, x.2.toWgsl)) p.params =
      p.params.map (·.1) := rfl
  rw [hn, Ir.bindParams_toWgsl]
  split
  · cases Ir.bindParams p.params args with
    | none => rfl
    | some ef =>
      show (WgslSel.execLets ops ef.1 _ ef.2 >>= _) = (execSDecls ops ef.1 p.decls ef.2 >>= _)
      rw [execSDecls_toWgsl ops ef.1 _ (SProgram.checked_decls h)]
      cases execSDecls ops ef.1 p.decls ef.2 with
      | none => rfl
      | some fenv => exact p.result.toWgsl_evalF32 ops ef.1 fenv (SProgram.checked_result h)
  · rfl

/-- The checked lowering: refuses a program that is not `SProgram.checked`. -/
def SProgram.toWgsl? (name : String) (p : SProgram) : Except String Wgsl.F32FnDef :=
  if p.checked then .ok (p.toWgsl name) else .error SProgram.uncheckedMessage

/-- Whenever the checked lowering succeeds, the WGSL AST returns what the program returns, over
every interface and on every list of arguments. -/
theorem SProgram.toWgsl?_eval {F : Type} (ops : CmpOps F) (name : String) (p : SProgram)
    (f : Wgsl.F32FnDef) (hf : p.toWgsl? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    WgslSel.fnEval ops f args = p.evalWith ops args := by
  unfold SProgram.toWgsl? at hf
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_evalF32 ops name h args
  · cases hf

/-- No `+`, `-`, `*`, `/`, `sqrt` or `trunc` of a lowered checked expression is a
const-expression (`Wgsl.Expr.noConstArith`): the leaves by the library's lemma, and a `select`
has none of its own. -/
theorem SExpr.toWgsl_noConstArith : ∀ s : SExpr, s.checked = true → s.toWgsl.noConstArith = true
  | .leaf e, h => Ir.FExpr.toWgsl_noConstArith e h
  | .selectLt a b t f, h => by
    simp only [SExpr.checked, Bool.and_eq_true] at h
    simp only [SExpr.toWgsl, Wgsl.Expr.noConstArith, a.toWgsl_noConstArith h.1.1.1.2,
      b.toWgsl_noConstArith h.1.1.2, t.toWgsl_noConstArith h.1.2, f.toWgsl_noConstArith h.2,
      Bool.and_self]

/-- Whenever the checked lowering succeeds, no `+`, `-`, `*`, `/`, `sqrt` or `trunc` of the WGSL
AST is a const-expression. -/
theorem SProgram.toWgsl?_noConstArith (name : String) (p : SProgram) (f : Wgsl.F32FnDef)
    (hf : p.toWgsl? name = .ok f) : f.noConstArith = true := by
  unfold SProgram.toWgsl? at hf
  split at hf
  · next h =>
    cases hf
    simp only [Wgsl.F32FnDef.noConstArith, SProgram.toWgsl, Bool.and_eq_true, List.all_eq_true,
      List.mem_map]
    refine ⟨⟨rfl, ?_⟩, p.result.toWgsl_noConstArith (SProgram.checked_result h)⟩
    rintro _ ⟨⟨n, e⟩, hd, rfl⟩
    exact e.toWgsl_noConstArith (SProgram.checked_decls h _ hd)
  · cases hf

-- `min`, `max` and `clamp` print as the comparison and the choice that define them, not as
-- the built-in `min`, `max` or `clamp`.
#guard (SExpr.min (.leaf (.var "x")) (.leaf (.lit 0 0))).toWgsl.print = "select(x, 0., (0.) < (x))"
#guard (SExpr.max (.leaf (.var "x")) (.leaf (.lit 0 0))).toWgsl.print = "select(x, 0., (x) < (0.))"
#guard (SExpr.clamp (.leaf (.var "x")) (.leaf (.lit 0 0)) (.leaf (.lit 1 0))).toWgsl.print =
  "select(select(x, 0., (x) < (0.)), 1., (1.) < (x))"
-- A comparison of two literals is refused by the check, and has no value in the semantics.
#guard (SProgram.mk [("x", .f32)] [] (.selectLt (.leaf (.lit 0 0)) (.leaf (.lit 1 0))
  (.leaf (.var "x")) (.leaf (.var "x")))).toWgsl? "f" matches .error _
#guard WgslSel.evalF32 CmpOps.rne [] [("x", 0)]
  (.select .lt (.f32Lit 0 0) (.f32Lit 1 0) (.var "x") (.var "x")) = none

end PosterizeF32
