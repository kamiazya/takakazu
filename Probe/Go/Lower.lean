import Probe.Go.Ast

/-!
# Lowering the straight-line `u32` IR to the Go AST

`Ir.Program.toGo` and `Ir.ArrayProgram.toGo` map a program of the shared IR to the Go AST:
`decl` to `var n uint32 = e`, `assign` to `n = e`, each operator to the same Go operator (the
complement `not a` to `a ^ 4294967295`, `Ir.not_eq_xor_allOnes`; Go's unary `^` on an untyped
constant is negative and would not compile), a constant shift to a shift by the literal count,
`select` to a call of `selEq` / `selLt`.

The Go lowering does not realize rotation (`rotl`; Go has no rotation operator, only
`math/bits.RotateLeft32`) nor `loop`: `goSupported` rejects them, and the checked lowering
refuses them with the refusal kind `capability`. Everything else that the IR's own check
(`Ir.Program.checked`) admits is lowered; the IR's check is reused unchanged as the
precondition, together with Go's reserved words (`goNamesOk`).

`toGo_eval`: for every checked, Go-supported program and every list of arguments, the Go AST
returns what the IR program returns (both `none` included). Proof obligations used from the
library: `Ir.Expr.nonZero_eval` (divisors), `Ir.not_eq_xor_allOnes`, and the scope analysis
`Ir.inScope` (every assignment targets a declared, hence mutable, variable: Go would also
accept an assignment to a parameter, which the IR gives no value). `Ir.Expr.below32_eval` is
not needed: Go defines a shift by 32 or more (it gives `0`, as `BitVec`).
-/

namespace Probe.Go

open Evidentc

/-! ## Support and names -/

/-- The expression has no rotation. -/
def goSupportedExpr : Ir.Expr → Bool
  | .var _ | .lit _ => true
  | .rotl _ _ => false
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b
  | .shlBy a b | .shrBy a b => goSupportedExpr a && goSupportedExpr b
  | .not a | .shl a _ | .shr a _ => goSupportedExpr a
  | .select _ a b t f =>
    goSupportedExpr a && goSupportedExpr b && goSupportedExpr t && goSupportedExpr f

/-- Straight-line statements (no `loop`) whose expressions have no rotation. -/
def goSupportedStmts : List Ir.Stmt → Bool
  | [] => true
  | .decl _ e :: ss | .assign _ e :: ss => goSupportedExpr e && goSupportedStmts ss
  | .loop .. :: _ => false

/-- Go's keywords and predeclared identifiers (go1.24 specification, "Keywords",
"Predeclared identifiers"), and the blank identifier. A name among them is refused, even
where Go would allow shadowing a predeclared identifier. -/
def goReserved : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough",
   "for", "func", "go", "goto", "if", "import", "interface", "map", "package", "range",
   "return", "select", "struct", "switch", "type", "var",
   "any", "bool", "byte", "comparable", "complex64", "complex128", "error", "float32",
   "float64", "int", "int8", "int16", "int32", "int64", "rune", "string", "uint", "uint8",
   "uint16", "uint32", "uint64", "uintptr", "true", "false", "iota", "nil", "append", "cap",
   "clear", "close", "complex", "copy", "delete", "imag", "len", "make", "max", "min", "new",
   "panic", "print", "println", "real", "recover", "_"]

def goNamesOk (names : List String) : Bool := names.all (!goReserved.contains ·)

/-! ## The lowering -/

def lowerExpr : Ir.Expr → Expr
  | .var n => .var n
  | .lit v => .lit v
  | .xor a b => .bin .xor (lowerExpr a) (lowerExpr b)
  | .and a b => .bin .and (lowerExpr a) (lowerExpr b)
  | .or a b => .bin .or (lowerExpr a) (lowerExpr b)
  | .not a => .bin .xor (lowerExpr a) (.lit 0xFFFFFFFF)
  | .shl a k => .shlK (lowerExpr a) k
  | .shr a k => .shrK (lowerExpr a) k
  | .add a b => .bin .add (lowerExpr a) (lowerExpr b)
  | .sub a b => .bin .sub (lowerExpr a) (lowerExpr b)
  | .mul a b => .bin .mul (lowerExpr a) (lowerExpr b)
  | .rotl a _ => lowerExpr a -- not supported; refused before lowering
  | .rem a b => .bin .rem (lowerExpr a) (lowerExpr b)
  | .div a b => .bin .div (lowerExpr a) (lowerExpr b)
  | .shlBy a b => .bin .shl (lowerExpr a) (lowerExpr b)
  | .shrBy a b => .bin .shr (lowerExpr a) (lowerExpr b)
  | .select op a b t f => .sel op (lowerExpr a) (lowerExpr b) (lowerExpr t) (lowerExpr f)

def lowerStmts : List Ir.Stmt → List Stmt
  | [] => []
  | .decl n e :: ss => .varDecl n (lowerExpr e) :: lowerStmts ss
  | .assign n e :: ss => .assign n (lowerExpr e) :: lowerStmts ss
  | .loop .. :: ss => lowerStmts ss -- not supported; refused before lowering

def toGo (name : String) (p : Ir.Program) : U32FnDef :=
  ⟨name, p.params, lowerStmts p.body, lowerExpr p.result⟩

def toGoArray (name : String) (p : Ir.ArrayProgram) : ArrayFnDef :=
  ⟨name, p.params, lowerStmts p.body, p.results.map lowerExpr⟩

/-! ## Expressions -/

theorem lowerExpr_eval (env : Ir.Env) :
    ∀ e : Ir.Expr, e.checked = true → goSupportedExpr e = true →
      (lowerExpr e).eval env = e.eval env
  | .var _, _, _ | .lit _, _, _ => rfl
  | .xor a b, h, s | .and a b, h, s | .or a b, h, s => by
    simp only [Ir.Expr.checked, goSupportedExpr, Bool.and_eq_true] at h s
    simp only [lowerExpr, Expr.eval, Ir.Expr.eval, lowerExpr_eval env a h.1 s.1,
      lowerExpr_eval env b h.2 s.2]
    rfl
  | .add a b, h, s | .sub a b, h, s | .mul a b, h, s => by
    simp only [Ir.Expr.checked, goSupportedExpr, Bool.and_eq_true] at h s
    simp only [lowerExpr, Expr.eval, Ir.Expr.eval, lowerExpr_eval env a h.1.2 s.1,
      lowerExpr_eval env b h.2 s.2]
    rfl
  | .shlBy a b, h, s | .shrBy a b, h, s => by
    simp only [Ir.Expr.checked, goSupportedExpr, Bool.and_eq_true] at h s
    simp only [lowerExpr, Expr.eval, Ir.Expr.eval, lowerExpr_eval env a h.1.2 s.1,
      lowerExpr_eval env b h.2 s.2]
    rfl
  | .not a, h, s => by
    simp only [Ir.Expr.checked, goSupportedExpr] at h s
    simp only [lowerExpr, Expr.eval, Ir.Expr.eval, lowerExpr_eval env a h s]
    cases Ir.Expr.eval env a with
    | none => simp only [Option.bind_eq_bind, Option.bind_none]
    | some x =>
      show BinOp.apply .xor x 0xFFFFFFFF = some (~~~x)
      rw [apply_xor, Ir.not_eq_xor_allOnes]
  | .shl a k, h, s | .shr a k, h, s => by
    simp only [Ir.Expr.checked, goSupportedExpr, Bool.and_eq_true] at h s
    simp only [lowerExpr, Expr.eval, Ir.Expr.eval, lowerExpr_eval env a h.2 s]
  | .rem a b, h, s => by
    simp only [Ir.Expr.checked, goSupportedExpr, Bool.and_eq_true] at h s
    simp only [lowerExpr, Expr.eval, Ir.Expr.eval, lowerExpr_eval env a h.1.2 s.1,
      lowerExpr_eval env b h.2 s.2]
    cases Ir.Expr.eval env a with
    | none => simp only [Option.bind_eq_bind, Option.bind_none]
    | some x =>
      cases hb : Ir.Expr.eval env b with
      | none => simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y h.1.1 hb
        show (if y = 0 then none else _) = _
        rw [ite_cond_eq_false _ _ (eq_false hy)]; rfl
  | .div a b, h, s => by
    simp only [Ir.Expr.checked, goSupportedExpr, Bool.and_eq_true] at h s
    simp only [lowerExpr, Expr.eval, Ir.Expr.eval, lowerExpr_eval env a h.1.2 s.1,
      lowerExpr_eval env b h.2 s.2]
    cases Ir.Expr.eval env a with
    | none => simp only [Option.bind_eq_bind, Option.bind_none]
    | some x =>
      cases hb : Ir.Expr.eval env b with
      | none => simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y h.1.1.1 hb
        show (if y = 0 then none else _) = _
        rw [ite_cond_eq_false _ _ (eq_false hy)]; rfl
  | .select op a b t f, h, s => by
    simp only [Ir.Expr.checked, goSupportedExpr, Bool.and_eq_true] at h s
    simp only [lowerExpr, Expr.eval, Ir.Expr.eval, lowerExpr_eval env a h.1.1.1.1 s.1.1.1,
      lowerExpr_eval env b h.1.1.1.2 s.1.1.2, lowerExpr_eval env t h.1.1.2 s.1.2,
      lowerExpr_eval env f h.1.2 s.2]
  | .rotl _ _, _, s => by simp [goSupportedExpr] at s

/-! ## Statements -/

/-- An assignment keeps the flag of every binding: a name bound mutably stays bound mutably. -/
theorem lookup_cons (a : String) (mu : Bool) (x : BitVec 32) (rest : Ir.Env) (m : String) :
    Ir.Env.lookup ((a, mu, x) :: rest) m = if a = m then some (mu, x) else rest.lookup m := rfl

theorem set_cons (a : String) (mu : Bool) (x : BitVec 32) (rest : Ir.Env) (n : String)
    (w : BitVec 32) : Ir.Env.set ((a, mu, x) :: rest) n w =
      if a = n then (a, mu, w) :: rest else (a, mu, x) :: rest.set n w := rfl

theorem lookup_set_mut : ∀ (env : Ir.Env) (n : String) (w : BitVec 32) (m : String)
    (v : BitVec 32), env.lookup m = some (true, v) → ∃ v', (env.set n w).lookup m = some (true, v')
  | [], _, _, _, _, h => nomatch h
  | (a, mu, x) :: rest, n, w, m, v, h => by
    rw [lookup_cons] at h
    by_cases ham : a = m
    · rw [if_pos ham, Option.some.injEq, Prod.mk.injEq] at h
      by_cases han : a = n
      · exact ⟨w, by rw [set_cons, if_pos han, lookup_cons, if_pos ham, h.1]⟩
      · exact ⟨x, by rw [set_cons, if_neg han, lookup_cons, if_pos ham, h.1]⟩
    · rw [if_neg ham] at h
      by_cases han : a = n
      · exact ⟨v, by rw [set_cons, if_pos han, lookup_cons, if_neg ham]; exact h⟩
      · obtain ⟨v', hv'⟩ := lookup_set_mut rest n w m v h
        exact ⟨v', by rw [set_cons, if_neg han, lookup_cons, if_neg ham]; exact hv'⟩

/-- The names in `muts` are bound mutably in `env`. -/
def MutsBound (muts : List String) (env : Ir.Env) : Prop :=
  ∀ m, muts.contains m = true → ∃ v, env.lookup m = some (true, v)

theorem execStmts_lower : ∀ (ss : List Ir.Stmt) (vars muts : List String)
    (after : List String → Bool) (env : Ir.Env),
    Ir.stmtsChecked ss = true → goSupportedStmts ss = true →
    Ir.inScope vars muts after ss = true → MutsBound muts env →
    execStmts env (lowerStmts ss) = Ir.execStmts env ss
  | [], _, _, _, _, _, _, _, _ => rfl
  | .decl n e :: ss, vars, muts, after, env, hc, hs, hi, hm => by
    simp only [Ir.stmtsChecked, Ir.Stmt.checked, Bool.and_eq_true] at hc
    simp only [goSupportedStmts, Bool.and_eq_true] at hs
    simp only [Ir.inScope, Bool.and_eq_true] at hi
    simp only [lowerStmts, execStmts, Ir.execStmts, Stmt.exec, Ir.Stmt.exec,
      lowerExpr_eval env e hc.1 hs.1]
    cases he : Ir.Expr.eval env e with
    | none => rfl
    | some v =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      refine execStmts_lower ss (n :: vars) (n :: muts) after _ hc.2 hs.2 hi.2 ?_
      intro m hmc
      by_cases hnm : n = m
      · exact ⟨v, by rw [lookup_cons, if_pos hnm]⟩
      · have hmc' : muts.contains m = true := by
          simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hmc
          rcases hmc with h | h
          · exact absurd h.symm hnm
          · exact h
        obtain ⟨w, hw⟩ := hm m hmc'
        exact ⟨w, by rw [lookup_cons, if_neg hnm]; exact hw⟩
  | .assign n e :: ss, vars, muts, after, env, hc, hs, hi, hm => by
    simp only [Ir.stmtsChecked, Ir.Stmt.checked, Bool.and_eq_true] at hc
    simp only [goSupportedStmts, Bool.and_eq_true] at hs
    simp only [Ir.inScope, Ir.Stmt.inScope, Bool.and_eq_true] at hi
    obtain ⟨w0, hw0⟩ := hm n hi.1.1
    simp only [lowerStmts, execStmts, Ir.execStmts, Stmt.exec, Ir.Stmt.exec,
      lowerExpr_eval env e hc.1 hs.1, hw0]
    cases he : Ir.Expr.eval env e with
    | none => rfl
    | some v =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true]
      refine execStmts_lower ss vars muts after _ hc.2 hs.2 hi.2 ?_
      intro m hmc
      obtain ⟨u, hu⟩ := hm m hmc
      exact lookup_set_mut env n v m u hu
  | .loop .. :: _, _, _, _, _, _, hs, _, _ => by simp [goSupportedStmts] at hs

/-! ## Programs -/

/-- What the Go lowering requires beyond the IR's check. -/
def goOk (p : Ir.Program) : Bool :=
  goSupportedStmts p.body && goSupportedExpr p.result &&
    goNamesOk (p.params ++ Ir.declNames p.body)

def goOkArray (p : Ir.ArrayProgram) : Bool :=
  goSupportedStmts p.body && p.results.all goSupportedExpr &&
    goNamesOk (p.params ++ Ir.declNames p.body)

theorem toGo_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (hg : goOk p = true) (args : List (BitVec 32)) : (toGo name p).eval args = p.eval args := by
  have hc := h
  rw [Ir.Program.checked_eq] at hc
  simp only [Bool.and_eq_true] at hc
  simp only [goOk, Bool.and_eq_true] at hg
  simp only [U32FnDef.eval, Ir.Program.eval, toGo]
  by_cases ha : p.params.Nodup ∧ args.length = p.params.length
  · simp only [ha, and_self, ↓reduceIte]
    rw [execStmts_lower p.body p.params [] _ _ hc.1.1.1.1.1.1 hg.1.1 hc.2
      (fun m hm => by simp at hm)]
    cases Ir.execStmts (Ir.paramEnv p.params args) p.body with
    | none => rfl
    | some env => exact lowerExpr_eval env p.result hc.1.1.1.1.1.2 hg.1.2
  · simp only [ha, ↓reduceIte]

theorem mapM_lowerExpr (env : Ir.Env) : ∀ (rs : List Ir.Expr), rs.all (·.checked) = true →
    rs.all goSupportedExpr = true →
    (rs.map lowerExpr).mapM (·.eval env) = rs.mapM (·.eval env)
  | [], _, _ => rfl
  | r :: rs, h, s => by
    simp only [List.all_cons, Bool.and_eq_true] at h s
    simp only [List.map_cons, List.mapM_cons, lowerExpr_eval env r h.1 s.1,
      mapM_lowerExpr env rs h.2 s.2]

theorem toGoArray_eval (name : String) (p : Ir.ArrayProgram) (h : p.checked = true)
    (hg : goOkArray p = true) (args : List (BitVec 32)) :
    (toGoArray name p).eval args = p.eval args := by
  have hc := h
  rw [Ir.ArrayProgram.checked_eq] at hc
  simp only [Bool.and_eq_true] at hc
  simp only [goOkArray, Bool.and_eq_true] at hg
  simp only [ArrayFnDef.eval, Ir.ArrayProgram.eval, toGoArray]
  by_cases ha : p.params.Nodup ∧ args.length = p.params.length
  · simp only [ha, and_self, ↓reduceIte]
    rw [execStmts_lower p.body p.params [] _ _ hc.1.1.1.1.1.1.1 hg.1.1 hc.2
      (fun m hm => by simp at hm)]
    cases Ir.execStmts (Ir.paramEnv p.params args) p.body with
    | none => rfl
    | some env => exact mapM_lowerExpr env p.results hc.1.1.1.1.1.1.2 hg.1.2
  · simp only [ha, ↓reduceIte]

end Probe.Go
