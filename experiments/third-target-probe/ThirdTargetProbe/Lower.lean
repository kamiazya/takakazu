import ThirdTargetProbe.Go
import TargetCapabilities

/-!
# Lowering the shared `u32` IR to Go, and Go's legality

`lowerExpr`, `lowerStmts` and `lowerProgram` map `Evidentc.Ir.Program` to the Go AST of
`ThirdTargetProbe.Go`: each operator to the Go operator, `not a` to `a ^ uint32(4294967295)`
(`Evidentc.Ir.not_eq_xor_allOnes`), a rotation to `mathBits.RotateLeft32`, `select` to the
helper call `selectU32`, a declaration to `:=` and a loop to a counting `for`.

Go's legality reuses the issue lists of `experiments/target-capabilities`
(`TargetCapabilities.Program.issues`), keeping only the reasons Go needs (`goShared`), and adds
the issues of Go's own (`GoReason`). Of the reasons that target-capabilities files under
`Scope.ir`, Go needs the zero divisor and the loop count (its AST semantics gives no value
without them) and the naming and scope rules (the compiler's); it does not need the bounds of
the shift and rotation amounts or of a shift by an expression, which target-capabilities files
under `Scope.rustAndWgsl`, because Go defines those operations for every amount.

`lowerProgram_eval_of` proves that, for every program with no issue that the Go AST semantics
needs (`goReady`) and every list of arguments, the Go function returns what the program
returns. `lowerProgram_eval_of_legal` is the corollary for `goLegal`, which also has the
tool-only reasons. Which reasons are tool-only (not used by any proof) is `GoReason.semantic`
and `goSharedSem`.
-/

namespace ThirdTargetProbe

open Evidentc TargetCapabilities

/-! ## The lowering -/

def lowerExpr : Ir.Expr → Go.Expr
  | .var n => .ident n
  | .lit v => .lit v
  | .xor a b => .xor (lowerExpr a) (lowerExpr b)
  | .and a b => .and (lowerExpr a) (lowerExpr b)
  | .or a b => .or (lowerExpr a) (lowerExpr b)
  | .not a => .xor (lowerExpr a) (.lit 0xFFFFFFFF)
  | .shl a k => .shlK (lowerExpr a) k
  | .shr a k => .shrK (lowerExpr a) k
  | .add a b => .add (lowerExpr a) (lowerExpr b)
  | .sub a b => .sub (lowerExpr a) (lowerExpr b)
  | .mul a b => .mul (lowerExpr a) (lowerExpr b)
  | .rotl a k => .rotl (lowerExpr a) k
  | .rem a b => .rem (lowerExpr a) (lowerExpr b)
  | .div a b => .quo (lowerExpr a) (lowerExpr b)
  | .shlBy a b => .shl (lowerExpr a) (lowerExpr b)
  | .shrBy a b => .shr (lowerExpr a) (lowerExpr b)
  | .select op a b t f => .sel op (lowerExpr a) (lowerExpr b) (lowerExpr t) (lowerExpr f)

mutual
def lowerStmt : Ir.Stmt → Go.Stmt
  | .decl n e => .define n (lowerExpr e)
  | .assign n e => .assign n (lowerExpr e)
  | .loop i n body => .forUpTo i n (lowerStmts body)

def lowerStmts : List Ir.Stmt → List Go.Stmt
  | [] => []
  | s :: ss => lowerStmt s :: lowerStmts ss
end

def lowerProgram (name : String) (p : Ir.Program) : Go.FnDef :=
  ⟨name, p.params, lowerStmts p.body, lowerExpr p.result⟩

/-! ## Go's own reasons -/

/-- A restriction of Go that the shared IR's check does not express. -/
inductive GoReason where
  /-- `+`, `-`, `*`, `<<` or a shift by an expression with both operands constant: a typed
  constant expression, which Go rejects when its exact value is not representable. -/
  | constOverflow
  /-- A constant shift count of `2^32` or more (not representable by a 32-bit `uint`) or a
  rotation count of `2^31` or more (not representable by a 32-bit `int`). -/
  | countRange
  /-- A Go keyword or predeclared identifier (shadowing `uint32` would break the printed
  conversions). -/
  | reservedName
  /-- A name declared twice in one block, or a name of the function's outermost block that is
  a parameter's ("no new variables on left side of :="). -/
  | redeclaration
  /-- A variable declared and never used, which gc rejects ("declared and not used"). -/
  | unusedVariable
  deriving DecidableEq, Repr

/-- Whether the Go lowering theorem needs the reason. -/
def GoReason.semantic : GoReason → Bool
  | .constOverflow | .countRange => true
  | .reservedName | .redeclaration | .unusedVariable => false

structure GoIssue where
  op : Op
  reason : GoReason
  deriving DecidableEq, Repr

def needGo (c : Bool) (is : List GoIssue) : List GoIssue := if c then [] else is

/-- The shared reasons that apply to Go: the zero divisor, the loop count, the naming and
scope rules. -/
def goShared : Reason → Bool
  | .divisorNotNonZero | .loopCountRange | .nameNotLowerSnake | .nameOutOfScope => true
  | _ => false

/-- The shared reasons that the Go lowering theorem needs. -/
def goSharedSem : Reason → Bool
  | .divisorNotNonZero | .loopCountRange => true
  | _ => false

/-- The expression is a Go constant expression after lowering (`lowerExpr_isConst`). -/
def goConst : Ir.Expr → Bool
  | .var _ => false
  | .lit _ => true
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b
  | .shlBy a b | .shrBy a b => goConst a && goConst b
  | .not a | .shl a _ | .shr a _ => goConst a
  | .rotl _ _ | .select _ _ _ _ _ => false

theorem lowerExpr_isConst : ∀ e : Ir.Expr, (lowerExpr e).isConst = goConst e
  | .var _ | .lit _ | .rotl _ _ | .select _ _ _ _ _ => rfl
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b
  | .shlBy a b | .shrBy a b => by
    simp [lowerExpr, Go.Expr.isConst, goConst, lowerExpr_isConst a, lowerExpr_isConst b]
  | .not a => by simp [lowerExpr, Go.Expr.isConst, goConst, lowerExpr_isConst a]
  | .shl a _ | .shr a _ => by simp [lowerExpr, Go.Expr.isConst, goConst, lowerExpr_isConst a]

/-- The Go issues of an expression. -/
def Expr.goIssues : Ir.Expr → List GoIssue
  | .var _ | .lit _ => []
  | .xor a b => Expr.goIssues a ++ Expr.goIssues b
  | .and a b => Expr.goIssues a ++ Expr.goIssues b
  | .or a b => Expr.goIssues a ++ Expr.goIssues b
  | .not a => Expr.goIssues a
  | .shl a k => needGo (decide (k < 2 ^ 32)) [⟨.shl, .countRange⟩] ++
      needGo (!goConst a) [⟨.shl, .constOverflow⟩] ++ Expr.goIssues a
  | .shr a k => needGo (decide (k < 2 ^ 32)) [⟨.shr, .countRange⟩] ++ Expr.goIssues a
  | .add a b => needGo (!(goConst a && goConst b)) [⟨.add, .constOverflow⟩] ++
      Expr.goIssues a ++ Expr.goIssues b
  | .sub a b => needGo (!(goConst a && goConst b)) [⟨.sub, .constOverflow⟩] ++
      Expr.goIssues a ++ Expr.goIssues b
  | .mul a b => needGo (!(goConst a && goConst b)) [⟨.mul, .constOverflow⟩] ++
      Expr.goIssues a ++ Expr.goIssues b
  | .rotl a k => needGo (decide (k < 2 ^ 31)) [⟨.rotl, .countRange⟩] ++ Expr.goIssues a
  | .rem a b => Expr.goIssues a ++ Expr.goIssues b
  | .div a b => Expr.goIssues a ++ Expr.goIssues b
  | .shlBy a b => needGo (!(goConst a && goConst b)) [⟨.shlBy, .constOverflow⟩] ++
      Expr.goIssues a ++ Expr.goIssues b
  | .shrBy a b => Expr.goIssues a ++ Expr.goIssues b
  | .select _ a b t f => Expr.goIssues a ++ Expr.goIssues b ++ Expr.goIssues t ++ Expr.goIssues f

mutual
def Stmt.goIssues : Ir.Stmt → List GoIssue
  | .decl _ e | .assign _ e => Expr.goIssues e
  | .loop _ _ body => stmtsGoIssues body

def stmtsGoIssues : List Ir.Stmt → List GoIssue
  | [] => []
  | s :: ss => Stmt.goIssues s ++ stmtsGoIssues ss
end

/-! ## Go's naming, redeclaration and use rules (tool-only) -/

/-- The keywords of Go (§ Keywords). -/
def goKeywords : List String :=
  ["break", "default", "func", "interface", "select", "case", "defer", "go", "map", "struct",
    "chan", "else", "goto", "package", "switch", "const", "fallthrough", "if", "range", "type",
    "continue", "for", "import", "return", "var"]

/-- The predeclared identifiers of Go (§ Predeclared identifiers). -/
def goPredeclared : List String :=
  ["any", "bool", "byte", "comparable", "complex64", "complex128", "error", "float32",
    "float64", "int", "int8", "int16", "int32", "int64", "rune", "string", "uint", "uint8",
    "uint16", "uint32", "uint64", "uintptr", "true", "false", "iota", "nil", "append", "cap",
    "clear", "close", "complex", "copy", "delete", "imag", "len", "make", "max", "min", "new",
    "panic", "print", "println", "real", "recover"]

def goNameFree (n : String) : Bool := !goKeywords.contains n && !goPredeclared.contains n

mutual
/-- The statement reads the binding of `n` in scope before it (a loop whose counter is `n`
hides it in the body). -/
def Stmt.usesGo (n : String) : Ir.Stmt → Bool
  | .decl _ e | .assign _ e => e.reads n
  | .loop i _ body => i != n && usesGo n false body

/-- The statements read the binding of `n` in scope before them, before a declaration of `n`
hides it; `after` says whether what follows the block reads it. An assignment is not a use. -/
def usesGo (n : String) (after : Bool) : List Ir.Stmt → Bool
  | [] => after
  | s :: ss => Stmt.usesGo n s || ((match s with | .decl m _ => m != n | _ => true) && usesGo n after ss)
end

mutual
/-- Every variable that the statement declares in a nested block is used. -/
def Stmt.goUsed : Ir.Stmt → Bool
  | .decl _ _ | .assign _ _ => true
  | .loop _ _ body => goUsed (fun _ => false) body

/-- Every variable declared in the block is used by a later statement of it, or, for the
function's block, by the result (`after`). -/
def goUsed (after : String → Bool) : List Ir.Stmt → Bool
  | [] => true
  | s :: ss => Stmt.goUsed s &&
      (match s with | .decl m _ => usesGo m (after m) ss | _ => true) && goUsed after ss
end

mutual
/-- No nested block of the statement declares a name twice. -/
def Stmt.goRedeclFree : Ir.Stmt → Bool
  | .decl _ _ | .assign _ _ => true
  | .loop _ _ body => goRedeclFree [] body

/-- No name is declared twice in the block, nor is one of `seen` (the names already declared
in it, and for the function's block the parameters). -/
def goRedeclFree (seen : List String) : List Ir.Stmt → Bool
  | [] => true
  | s :: ss => Stmt.goRedeclFree s && match s with
    | .decl m _ => !seen.contains m && goRedeclFree (m :: seen) ss
    | _ => goRedeclFree seen ss
end

/-- The Go issues of a program. -/
def Program.goIssues (p : Ir.Program) : List GoIssue :=
  stmtsGoIssues p.body ++ Expr.goIssues p.result ++
    needGo ((p.params ++ Ir.declNames p.body).all goNameFree) [⟨.names, .reservedName⟩] ++
    needGo (goRedeclFree p.params p.body) [⟨.bindings, .redeclaration⟩] ++
    needGo (goUsed p.result.reads p.body) [⟨.bindings, .unusedVariable⟩]

/-- Legal for Go: no shared issue that applies to Go and no Go issue. -/
def goLegal (p : Ir.Program) : Bool :=
  clearOf goShared (Program.issues p) && (Program.goIssues p).isEmpty

/-- What the Go lowering theorem needs: no shared issue and no Go issue that the Go AST
semantics needs. -/
def goReady (p : Ir.Program) : Bool :=
  clearOf goSharedSem (Program.issues p) && (Program.goIssues p).all (!·.reason.semantic)

theorem goReady_of_goLegal {p : Ir.Program} (h : goLegal p = true) : goReady p = true := by
  simp only [goLegal, goReady, Bool.and_eq_true, List.isEmpty_iff] at h ⊢
  refine ⟨clearOf_mono (fun r hr => ?_) h.1, by simp [h.2]⟩
  cases r <;> simp_all [goSharedSem, goShared]

/-! ## The lowering theorem -/

@[simp] theorem all_needGo (P : GoIssue → Bool) (c : Bool) (is : List GoIssue) :
    (needGo c is).all P = (c || is.all P) := by
  cases c <;> rfl

/-- The simp set that evaluates the readiness hypotheses on the issue lists. -/
macro "go_simp" : tactic =>
  `(tactic| simp only [Expr.issues, Expr.goIssues, clearOf_append, clearOf_need, clearOf_cons,
    clearOf_nil, goSharedSem, List.all_append, List.all_cons, List.all_nil, all_needGo,
    GoReason.semantic, Bool.or_false, Bool.or_true, Bool.and_true, Bool.true_and,
    Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc, and_true, true_and]
    at *)

/-- An expression with no issue that the Go AST semantics needs has, in Go, the IR's value in
every environment. -/
theorem lowerExpr_eval_of (env : Ir.Env) : ∀ (e : Ir.Expr),
    clearOf goSharedSem (Expr.issues e) = true →
    (Expr.goIssues e).all (!·.reason.semantic) = true →
    (lowerExpr e).eval env = e.eval env
  | .var _, _, _ | .lit _, _, _ => rfl
  | .xor a b, h, g | .and a b, h, g | .or a b, h, g => by
    go_simp
    simp only [lowerExpr, Go.Expr.eval, Ir.Expr.eval, lowerExpr_eval_of env a h.1 g.1,
      lowerExpr_eval_of env b h.2 g.2]
  | .not a, h, g => by
    go_simp
    simp only [lowerExpr, Go.Expr.eval, Ir.Expr.eval, lowerExpr_eval_of env a h g,
      Ir.not_eq_xor_allOnes]
    cases Ir.Expr.eval env a <;> rfl
  | .shl a k, h, g => by
    go_simp
    obtain ⟨hk, hc, ga⟩ := g
    simp only [lowerExpr, Go.Expr.eval, Ir.Expr.eval, lowerExpr_isConst, hc,
      lowerExpr_eval_of env a h ga]
    simp [hk]
  | .shr a k, h, g => by
    go_simp
    obtain ⟨hk, ga⟩ := g
    simp only [lowerExpr, Go.Expr.eval, Ir.Expr.eval, lowerExpr_eval_of env a h ga, if_pos hk]
  | .add a b, h, g | .sub a b, h, g | .mul a b, h, g | .shlBy a b, h, g => by
    go_simp
    obtain ⟨hc, ga, gb⟩ := g
    simp only [lowerExpr, Go.Expr.eval, Ir.Expr.eval, lowerExpr_isConst, hc,
      lowerExpr_eval_of env a h.1 ga, lowerExpr_eval_of env b h.2 gb, if_false,
      Bool.false_eq_true]
  | .shrBy a b, h, g => by
    go_simp
    simp only [lowerExpr, Go.Expr.eval, Ir.Expr.eval, lowerExpr_eval_of env a h.1 g.1,
      lowerExpr_eval_of env b h.2 g.2]
  | .rotl a k, h, g => by
    go_simp
    obtain ⟨hk, ga⟩ := g
    simp only [lowerExpr, Go.Expr.eval, Ir.Expr.eval, lowerExpr_eval_of env a h ga, if_pos hk]
  | .rem a b, h, g | .div a b, h, g => by
    go_simp
    obtain ⟨hz, ha, hb⟩ := h
    simp only [lowerExpr, Go.Expr.eval, Ir.Expr.eval, lowerExpr_eval_of env a ha g.1,
      lowerExpr_eval_of env b hb g.2]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb' : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y hz hb'
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_neg hy]
  | .select op a b t f, h, g => by
    go_simp
    simp only [lowerExpr, Go.Expr.eval, Ir.Expr.eval, lowerExpr_eval_of env a h.1 g.1,
      lowerExpr_eval_of env b h.2.1 g.2.1, lowerExpr_eval_of env t h.2.2.1 g.2.2.1,
      lowerExpr_eval_of env f h.2.2.2 g.2.2.2]

mutual
/-- A statement with no issue that the Go AST semantics needs runs in Go as in the IR. -/
theorem lowerStmt_exec_of : ∀ (s : Ir.Stmt),
    clearOf goSharedSem (Stmt.issues s) = true →
    (Stmt.goIssues s).all (!·.reason.semantic) = true →
    ∀ env : Ir.Env, (lowerStmt s).exec env = s.exec env
  | .decl n e, h, g, env => by
    simp only [Stmt.issues, Stmt.goIssues] at h g
    simp only [lowerStmt, Go.Stmt.exec, Ir.Stmt.exec, lowerExpr_eval_of env e h g]
  | .assign n e, h, g, env => by
    simp only [Stmt.issues, Stmt.goIssues] at h g
    simp only [lowerStmt, Go.Stmt.exec, Ir.Stmt.exec, lowerExpr_eval_of env e h g]
  | .loop i n body, h, g, env => by
    simp only [Stmt.issues, Stmt.goIssues] at h g
    simp only [clearOf_append, clearOf_need, clearOf_cons, clearOf_nil, goSharedSem,
      Bool.or_false, Bool.or_true, Bool.and_true, Bool.true_and, Bool.not_true,
      Bool.not_false, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := lowerStmts_exec_of body h.2 g
    simp only [lowerStmt, Go.Stmt.exec, Ir.Stmt.exec, if_pos h.1, ih]

theorem lowerStmts_exec_of : ∀ (ss : List Ir.Stmt),
    clearOf goSharedSem (stmtsIssues ss) = true →
    (stmtsGoIssues ss).all (!·.reason.semantic) = true →
    ∀ env : Ir.Env, Go.execStmts env (lowerStmts ss) = Ir.execStmts env ss
  | [], _, _, _ => rfl
  | s :: ss, h, g, env => by
    simp only [stmtsIssues, stmtsGoIssues, clearOf_append, List.all_append,
      Bool.and_eq_true] at h g
    simp only [lowerStmts, Go.execStmts, Ir.execStmts, lowerStmt_exec_of s h.1 g.1 env]
    cases Ir.Stmt.exec env s with
    | none => rfl
    | some env' => exact lowerStmts_exec_of ss h.2 g.2 env'
end

/-- **H2.** For every program with no issue that the Go AST semantics needs, and every list of
arguments, the Go function lowered from it returns what the program returns. -/
theorem lowerProgram_eval_of (name : String) (p : Ir.Program) (h : goReady p = true)
    (args : List (BitVec 32)) : (lowerProgram name p).eval args = p.eval args := by
  simp only [goReady, Program.issues, Program.goIssues, clearOf_append, List.all_append,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hr⟩, -⟩, -⟩, -⟩, -⟩, ⟨⟨⟨⟨gb, gr⟩, -⟩, -⟩, -⟩⟩ := h
  simp only [Go.FnDef.eval, Ir.Program.eval, lowerProgram]
  -- `by_cases` and `if_pos`/`if_neg`, not `split`: under Lean v4.36.0 `split` splits one of the two
  -- `if`s on the same condition and leaves the other.
  by_cases hc : p.params.Nodup ∧ args.length = p.params.length
  · simp only [if_pos hc]
    rw [lowerStmts_exec_of p.body hb gb]
    cases Ir.execStmts (Ir.paramEnv p.params args) p.body with
    | none => rfl
    | some env => exact lowerExpr_eval_of env p.result hr gr
  · simp only [if_neg hc]

/-- The corollary for programs legal for Go. -/
theorem lowerProgram_eval_of_legal (name : String) (p : Ir.Program) (h : goLegal p = true)
    (args : List (BitVec 32)) : (lowerProgram name p).eval args = p.eval args :=
  lowerProgram_eval_of name p (goReady_of_goLegal h) args

end ThirdTargetProbe
