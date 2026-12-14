import TargetCapabilities.Split

/-!
# The Rust lowering needs no WGSL restriction

The lowering theorems of the shared library (`Evidentc.Ir.Expr.toRust_eval`,
`Evidentc.Ir.Program.toRust_eval`) assume `checked`, which includes WGSL's restrictions. The
theorems here prove the same value preservation, for the same lowering `Ir.Program.toRust`,
under a weaker hypothesis: no issue whose reason applies to Rust and that Rust's AST
semantics needs (`Reason.semFor .rust`). That excludes every WGSL reason and the tool-only
reasons (rustc's lints, the naming and scope rules), which the proofs do not use.
`Program.toRust_eval_of_legal` is the corollary for `Program.legalFor .rust`, that is
`Program.irValid ∧ Program.rustLegal`.

The proofs follow those of `Evidentc.Ir.RustLower`, with the hypotheses taken from the issue
lists instead of `checked`.
-/

namespace TargetCapabilities

open Evidentc Evidentc.Ir

/-- Rust's AST gives a lowered expression the IR's value wherever the expression has no issue
that Rust's semantics needs. -/
theorem Expr.toRust_eval_of (env : Ir.Env) :
    ∀ e : Ir.Expr, clearOf (Reason.semFor .rust) (Expr.issues e) = true →
      Rust.Expr.eval env e.toRust = Ir.Expr.eval env e
  | .var n, _ => by
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Ir.lookup_toRust]
  | .lit v, _ => by
    simp [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, v.isLt]
  | .xor a b, h | .and a b, h | .or a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨ha, hb⟩ := h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Expr.toRust_eval_of env a ha,
      Expr.toRust_eval_of env b hb, Rust.BinOp.apply]
    rfl
  | .not a, h => by
    simp only [Expr.issues] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Expr.toRust_eval_of env a h,
      Rust.BinOp.apply, Ir.not_eq_xor_allOnes]
    rfl
  | .shl a k, h | .shr a k, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hk32, ha⟩ := h
    have hk : k < 2 ^ 32 := Nat.lt_trans hk32 (by decide)
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Expr.toRust_eval_of env a ha, hk,
      if_true, Rust.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      first
      | show (if (BitVec.ofNat 32 k).toNat < 32 then some (x <<< (BitVec.ofNat 32 k).toNat)
          else none) = some (x <<< k)
        rw [Ir.shiftAmount k hk32, if_pos hk32]
      | show (if (BitVec.ofNat 32 k).toNat < 32 then some (x >>> (BitVec.ofNat 32 k).toNat)
          else none) = some (x >>> k)
        rw [Ir.shiftAmount k hk32, if_pos hk32]
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hv, ha, hb⟩ := h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Ir.Expr.hasVar_toRust, hv, if_true,
      Expr.toRust_eval_of env a ha, Expr.toRust_eval_of env b hb, Rust.Method.apply]
    rfl
  | .rotl a k, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hk32, hv, ha⟩ := h
    have hk : k < 2 ^ 32 := Nat.lt_trans hk32 (by decide)
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Ir.Expr.hasVar_toRust, hv, if_true,
      Expr.toRust_eval_of env a ha, hk]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x.rotateLeft (BitVec.ofNat 32 k).toNat)
        else none) = some (x.rotateLeft k)
      rw [Ir.shiftAmount k hk32, if_pos hk32]
  | .rem a b, h | .div a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hz, ha, hb⟩ := h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Expr.toRust_eval_of env a ha,
      Expr.toRust_eval_of env b hb]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb' : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y hz hb'
        simp only [Rust.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_neg hy]
  | .shlBy a b, h | .shrBy a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hz, ha, hb⟩ := h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Expr.toRust_eval_of env a ha,
      Expr.toRust_eval_of env b hb]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb' : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y.toNat < 32 := Ir.Expr.below32_eval env b y hz hb'
        simp only [Rust.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_pos hy]
  | .select op a b t f, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨ha, hb, ht, hf⟩ := h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Expr.toRust_eval_of env a ha,
      Expr.toRust_eval_of env b hb, Expr.toRust_eval_of env t ht, Expr.toRust_eval_of env f hf,
      Ir.CmpOp.apply_toRust]

mutual
/-- A statement with no issue that Rust's semantics needs runs in Rust as in the IR. -/
theorem Stmt.toRust_exec_of : ∀ (s : Ir.Stmt), clearOf (Reason.semFor .rust) (Stmt.issues s) = true →
    ∀ env : Ir.Env, Rust.Stmt.exec env s.toRust = Ir.Stmt.exec env s
  | .decl n e, h, env => by
    simp only [Stmt.issues] at h
    simp only [Ir.Stmt.toRust, Rust.Stmt.exec, Ir.Stmt.exec, Expr.toRust_eval_of env e h]
  | .assign n e, h, env => by
    simp only [Stmt.issues] at h
    simp only [Ir.Stmt.toRust, Rust.Stmt.exec, Ir.Stmt.exec, Expr.toRust_eval_of env e h,
      Ir.lookup_toRust, Ir.set_toRust]
  | .loop i n body, h, env => by
    simp only [Stmt.issues] at h
    issue_simp
    obtain ⟨hn, hb⟩ := h
    have ih := stmtsToRust_exec_of body hb
    simp only [Ir.Stmt.toRust, Rust.Stmt.exec, Ir.Stmt.exec, if_pos hn, ih, Ir.execLet_dropScope]

/-- Such statements, printed as a block, run in Rust as `Ir.execLet` runs them. -/
theorem stmtsToRust_exec_of : ∀ (ss : List Ir.Stmt), clearOf (Reason.semFor .rust) (stmtsIssues ss) = true →
    ∀ env : Ir.Env, Rust.execStmts env (Ir.stmtsToRust ss) = Ir.execLet env ss
  | [], _, _ => rfl
  | .decl n e :: ss, h, env => by
    simp only [stmtsIssues, Stmt.issues, clearOf_append, Bool.and_eq_true] at h
    have ih := stmtsToRust_exec_of ss h.2
    cases ha : Ir.assigned n ss <;>
      simp only [Ir.stmtsToRust, ha, Rust.execStmts, Rust.Stmt.exec, Ir.execLet,
        Expr.toRust_eval_of env e h.1, if_true, if_false, Bool.false_eq_true, ih] <;>
      cases Ir.Expr.eval env e <;> rfl
  | .assign n e :: ss, h, env | .loop n _ e :: ss, h, env => by
    simp only [stmtsIssues, clearOf_append, Bool.and_eq_true] at h
    simp only [Ir.stmtsToRust, Rust.execStmts, Ir.execLet, Stmt.toRust_exec_of _ h.1 env]
    cases Ir.Stmt.exec env _ with
    | none => rfl
    | some env' => exact stmtsToRust_exec_of ss h.2 env'
end

/-- The lowered block runs in Rust as the IR runs it: an expression has the same value after
both. -/
theorem stmtsToRust_eval_of (ss : List Ir.Stmt)
    (h : clearOf (Reason.semFor .rust) (stmtsIssues ss) = true) (env : Ir.Env) (x : Ir.Expr)
    (hx : clearOf (Reason.semFor .rust) (Expr.issues x) = true) :
    (Rust.execStmts env (Ir.stmtsToRust ss)).bind (Rust.Expr.eval · x.toRust) =
      (Ir.execStmts env ss).bind (Ir.Expr.eval · x) := by
  rw [stmtsToRust_exec_of ss h env, ← Ir.execLet_bind_eval]
  congr 1
  funext r
  exact Expr.toRust_eval_of r x hx

/-- **H2 for Rust.** For every program with no issue that Rust's AST semantics needs, and every
list of arguments, the Rust AST lowered by the shared `Ir.Program.toRust` returns what the IR
program returns. -/
theorem Program.toRust_eval_of (name : String) (p : Ir.Program)
    (h : clearOf (Reason.semFor .rust) (Program.issues p) = true)
    (args : List (BitVec 32)) : (p.toRust name).eval args = p.eval args := by
  simp only [Program.issues, clearOf_append, Bool.and_eq_true] at h
  have hb := h.1.1.1.1.1
  have hr := h.1.1.1.1.2
  simp only [Rust.U32FnDef.eval, Ir.Program.eval, Ir.Program.toRust]
  -- Both sides test the same condition, under `Decidable` instances that need not be the same,
  -- so `split` would split only one of them. `simp only [hc, ↓reduceIte]` decides each
  -- condition from `hc` and reduces each `if` whatever its instance (as the shared library's
  -- `Ir.Program.toWgsl_eval` and `Ir.Program.toRust_eval` do).
  by_cases hc : p.params.Nodup ∧ args.length = p.params.length
  · simp only [hc, and_self, ↓reduceIte]
    exact stmtsToRust_eval_of p.body hb _ p.result hr
  · simp only [hc, ↓reduceIte]

/-- The corollary for programs legal for Rust (`Program.irValid ∧ Program.rustLegal`). -/
theorem Program.toRust_eval_of_legal (name : String) (p : Ir.Program)
    (h : Program.legalFor .rust p = true) (args : List (BitVec 32)) :
    (p.toRust name).eval args = p.eval args :=
  Program.toRust_eval_of name p (semReady_of_legalFor .rust h) args

end TargetCapabilities
