import TargetCapabilities.Split

/-!
# The WGSL lowering needs no Rust restriction

The WGSL counterpart of `TargetCapabilities.RustLegal`: value preservation of the shared
`Ir.Program.toWgsl` (`Evidentc.Ir.Program.toWgsl_eval`) and the absence of a const-expression
`+`, `-`, `*` or `/` (`Evidentc.Ir.Program.toWgsl_noConstArith`), proven under the hypothesis
that the program has no issue whose reason applies to WGSL and that WGSL's AST semantics needs
(`Reason.semFor .wgsl`). Rust's reasons (E0689, the lints, Rust keywords) are not used, nor
WGSL's tool-only reasons (const-expression shifts, reserved names, redeclarations).
-/

namespace TargetCapabilities

open Evidentc Evidentc.Ir

/-- WGSL's AST gives a lowered expression the IR's value wherever the expression has no issue
that WGSL's semantics needs. -/
theorem Expr.toWgsl_eval_of (env : Ir.Env) :
    ∀ e : Ir.Expr, clearOf (Reason.semFor .wgsl) (Expr.issues e) = true →
      Wgsl.Expr.eval env e.toWgsl = Ir.Expr.eval env e
  | .var n, _ => by
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, Ir.lookup_toWgsl]
  | .lit v, _ => by
    simp [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, v.isLt]
  | .xor a b, h | .and a b, h | .or a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨ha, hb⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, Expr.toWgsl_eval_of env a ha,
      Expr.toWgsl_eval_of env b hb, Wgsl.BinOp.apply]
    rfl
  | .not a, h => by
    simp only [Expr.issues] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, Expr.toWgsl_eval_of env a h, Wgsl.BinOp.apply,
      Ir.not_eq_xor_allOnes]
    rfl
  | .shl a k, h | .shr a k, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hk32, ha⟩ := h
    have hk : k < 2 ^ 32 := Nat.lt_trans hk32 (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, Expr.toWgsl_eval_of env a ha, hk, if_true,
      Wgsl.BinOp.apply]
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
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.hasVar_toWgsl a hv, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, Ir.Expr.eval,
      Expr.toWgsl_eval_of env a ha, Expr.toWgsl_eval_of env b hb, Wgsl.BinOp.apply]
    rfl
  | .rotl a k, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hk32, hk0, ha⟩ := h
    have hk : k < 2 ^ 32 := Nat.lt_trans hk32 (by decide)
    have hk' : 32 - k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le 32 k) (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, Expr.toWgsl_eval_of env a ha, hk, hk', if_true]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (do
          let l ← Wgsl.BinOp.apply .shl x (BitVec.ofNat 32 k)
          let r ← Wgsl.BinOp.apply .shr x (BitVec.ofNat 32 (32 - k))
          Wgsl.BinOp.apply .xor l r) = some (x.rotateLeft k)
      have hs : 32 - k < 32 := by omega
      simp only [Wgsl.BinOp.apply, Ir.shiftAmount k hk32, Ir.shiftAmount (32 - k) hs,
        if_pos hk32, if_pos hs, Option.bind_eq_bind, Option.bind_some,
        Ir.rotateLeft_eq_xor x k hk32]
  | .rem a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hz, ha, hb⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, Expr.toWgsl_eval_of env a ha,
      Expr.toWgsl_eval_of env b hb]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb' : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y hz hb'
        simp only [Wgsl.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_neg hy]
  | .div a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hz, hv, ha, hb⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.hasVar_toWgsl a hv, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, Ir.Expr.eval,
      Expr.toWgsl_eval_of env a ha, Expr.toWgsl_eval_of env b hb]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb' : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y hz hb'
        simp only [Wgsl.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_neg hy]
  | .shlBy a b, h | .shrBy a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hz, ha, hb⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, Expr.toWgsl_eval_of env a ha,
      Expr.toWgsl_eval_of env b hb]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb' : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y.toNat < 32 := Ir.Expr.below32_eval env b y hz hb'
        simp only [Wgsl.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_pos hy]
  | .select op a b t f, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨ha, hb, ht, hf⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, Expr.toWgsl_eval_of env a ha,
      Expr.toWgsl_eval_of env b hb, Expr.toWgsl_eval_of env t ht, Expr.toWgsl_eval_of env f hf,
      Ir.CmpOp.apply_toWgsl]

mutual
/-- A statement with no issue that WGSL's semantics needs runs in WGSL as in the IR. -/
theorem Stmt.toWgsl_exec_of : ∀ (s : Ir.Stmt), clearOf (Reason.semFor .wgsl) (Stmt.issues s) = true →
    ∀ env : Ir.Env, Wgsl.Stmt.exec env s.toWgsl = Ir.Stmt.exec env s
  | .decl n e, h, env => by
    simp only [Stmt.issues] at h
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.exec, Ir.Stmt.exec, Expr.toWgsl_eval_of env e h]
  | .assign n e, h, env => by
    simp only [Stmt.issues] at h
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.exec, Ir.Stmt.exec, Expr.toWgsl_eval_of env e h,
      Ir.lookup_toWgsl, Ir.set_toWgsl]
  | .loop i n body, h, env => by
    simp only [Stmt.issues] at h
    issue_simp
    obtain ⟨hn, hi, hb⟩ := h
    have ih := stmtsToWgsl_exec_of body hb
    have hc : n < 2 ^ 32 ∧ i ∉ Wgsl.declNames (Ir.stmtsToWgsl body) := by
      rw [Ir.declNames_stmtsToWgsl]
      refine ⟨hn, fun hm => ?_⟩
      simp [hm] at hi
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.exec, Ir.Stmt.exec, if_pos hc, ih, Ir.execLet_dropScope]

/-- Such statements, printed as a block, run in WGSL as `Ir.execLet` runs them. -/
theorem stmtsToWgsl_exec_of : ∀ (ss : List Ir.Stmt), clearOf (Reason.semFor .wgsl) (stmtsIssues ss) = true →
    ∀ env : Ir.Env, Wgsl.execStmts env (Ir.stmtsToWgsl ss) = Ir.execLet env ss
  | [], _, _ => rfl
  | .decl n e :: ss, h, env => by
    simp only [stmtsIssues, Stmt.issues, clearOf_append, Bool.and_eq_true] at h
    have ih := stmtsToWgsl_exec_of ss h.2
    cases ha : Ir.assigned n ss <;>
      simp only [Ir.stmtsToWgsl, ha, Wgsl.execStmts, Wgsl.Stmt.exec, Ir.execLet,
        Expr.toWgsl_eval_of env e h.1, if_true, if_false, Bool.false_eq_true, ih] <;>
      cases Ir.Expr.eval env e <;> rfl
  | .assign n e :: ss, h, env | .loop n _ e :: ss, h, env => by
    simp only [stmtsIssues, clearOf_append, Bool.and_eq_true] at h
    simp only [Ir.stmtsToWgsl, Wgsl.execStmts, Ir.execLet, Stmt.toWgsl_exec_of _ h.1 env]
    cases Ir.Stmt.exec env _ with
    | none => rfl
    | some env' => exact stmtsToWgsl_exec_of ss h.2 env'
end

/-- The lowered block runs in WGSL as the IR runs it: an expression has the same value after
both. -/
theorem stmtsToWgsl_eval_of (ss : List Ir.Stmt)
    (h : clearOf (Reason.semFor .wgsl) (stmtsIssues ss) = true) (env : Ir.Env) (x : Ir.Expr)
    (hx : clearOf (Reason.semFor .wgsl) (Expr.issues x) = true) :
    (Wgsl.execStmts env (Ir.stmtsToWgsl ss)).bind (Wgsl.Expr.eval · x.toWgsl) =
      (Ir.execStmts env ss).bind (Ir.Expr.eval · x) := by
  rw [stmtsToWgsl_exec_of ss h env, ← Ir.execLet_bind_eval]
  congr 1
  funext r
  exact Expr.toWgsl_eval_of r x hx

/-- **H2 for WGSL.** For every program with no issue that WGSL's AST semantics needs, and every
list of arguments, the WGSL AST lowered by the shared `Ir.Program.toWgsl` returns what the IR
program returns. -/
theorem Program.toWgsl_eval_of (name : String) (p : Ir.Program)
    (h : clearOf (Reason.semFor .wgsl) (Program.issues p) = true)
    (args : List (BitVec 32)) : (p.toWgsl name).eval args = p.eval args := by
  simp only [Program.issues, clearOf_append, Bool.and_eq_true] at h
  simp only [Wgsl.U32FnDef.eval, Ir.Program.eval, Ir.Program.toWgsl]
  -- Both sides test the same condition, under `Decidable` instances that need not be the same,
  -- so `split` would split only one of them. `simp only [hc, ↓reduceIte]` decides each
  -- condition from `hc` and reduces each `if` whatever its instance (as the shared library's
  -- `Ir.Program.toWgsl_eval` and `Ir.Program.toRust_eval` do).
  by_cases hc : p.params.Nodup ∧ args.length = p.params.length
  · simp only [hc, and_self, ↓reduceIte]
    exact stmtsToWgsl_eval_of p.body h.1.1.1.1.1 _ p.result h.1.1.1.1.2
  · simp only [hc, ↓reduceIte]

/-- The corollary for programs legal for WGSL (`Program.irValid ∧ Program.wgslLegal`). -/
theorem Program.toWgsl_eval_of_legal (name : String) (p : Ir.Program)
    (h : Program.legalFor .wgsl p = true) (args : List (BitVec 32)) :
    (p.toWgsl name).eval args = p.eval args :=
  Program.toWgsl_eval_of name p (semReady_of_legalFor .wgsl h) args

/-- In the lowering of an expression with no issue that WGSL's semantics needs, no `+`, `-`,
`*` or `/` is a const-expression. -/
theorem Expr.toWgsl_noConstArith_of :
    ∀ e : Ir.Expr, clearOf (Reason.semFor .wgsl) (Expr.issues e) = true →
      e.toWgsl.noConstArith = true
  | .var _, _ | .lit _, _ => rfl
  | .xor a b, h | .and a b, h | .or a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨ha, hb⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, Expr.toWgsl_noConstArith_of a ha,
      Expr.toWgsl_noConstArith_of b hb, Bool.and_self]
  | .rem a b, h | .shlBy a b, h | .shrBy a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨_, ha, hb⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, Expr.toWgsl_noConstArith_of a ha,
      Expr.toWgsl_noConstArith_of b hb, Bool.and_self]
  | .not a, h => by
    simp only [Expr.issues] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, Expr.toWgsl_noConstArith_of a h, Bool.and_true]
  | .shl a _, h | .shr a _, h => by
    simp only [Expr.issues] at h
    issue_simp
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, Expr.toWgsl_noConstArith_of a h.2, Bool.and_true]
  | .rotl a _, h => by
    simp only [Expr.issues] at h
    issue_simp
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, Expr.toWgsl_noConstArith_of a h.2.2, Bool.and_true]
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨hv, ha, hb⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Ir.Expr.hasVar_toWgsl a hv, Bool.or_true,
      Bool.true_or, Bool.true_and, Expr.toWgsl_noConstArith_of a ha,
      Expr.toWgsl_noConstArith_of b hb, Bool.and_self]
  | .div a b, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨_, hv, ha, hb⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Ir.Expr.hasVar_toWgsl a hv, Bool.or_true,
      Bool.true_or, Bool.true_and, Expr.toWgsl_noConstArith_of a ha,
      Expr.toWgsl_noConstArith_of b hb, Bool.and_self]
  | .select _ a b t f, h => by
    simp only [Expr.issues] at h
    issue_simp
    obtain ⟨ha, hb, ht, hf⟩ := h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Expr.toWgsl_noConstArith_of a ha,
      Expr.toWgsl_noConstArith_of b hb, Expr.toWgsl_noConstArith_of t ht,
      Expr.toWgsl_noConstArith_of f hf, Bool.and_self]

mutual
theorem Stmt.toWgsl_noConstArith_of : ∀ s : Ir.Stmt,
    clearOf (Reason.semFor .wgsl) (Stmt.issues s) = true → s.toWgsl.noConstArith = true
  | .decl _ e, h | .assign _ e, h => by
    simp only [Stmt.issues] at h
    exact Expr.toWgsl_noConstArith_of e h
  | .loop _ _ body, h => by
    simp only [Stmt.issues] at h
    issue_simp
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.noConstArith, stmtsToWgsl_noConstArith_of body h.2.2]

theorem stmtsToWgsl_noConstArith_of : ∀ ss : List Ir.Stmt,
    clearOf (Reason.semFor .wgsl) (stmtsIssues ss) = true →
      Wgsl.stmtsNoConstArith (Ir.stmtsToWgsl ss) = true
  | [], _ => rfl
  | .decl n e :: ss, h => by
    simp only [stmtsIssues, Stmt.issues, clearOf_append, Bool.and_eq_true] at h
    rw [Ir.stmtsToWgsl, Wgsl.stmtsNoConstArith, stmtsToWgsl_noConstArith_of ss h.2, Bool.and_true]
    split <;> exact Expr.toWgsl_noConstArith_of e h.1
  | .assign n e :: ss, h | .loop n _ e :: ss, h => by
    simp only [stmtsIssues, clearOf_append, Bool.and_eq_true] at h
    simp only [Ir.stmtsToWgsl, Wgsl.stmtsNoConstArith, Stmt.toWgsl_noConstArith_of _ h.1,
      stmtsToWgsl_noConstArith_of ss h.2, Bool.and_self]
end

/-- For every program with no issue that WGSL's semantics needs, no `+`, `-`, `*` or `/` of
the lowered WGSL AST is a const-expression. -/
theorem Program.toWgsl_noConstArith_of (name : String) (p : Ir.Program)
    (h : clearOf (Reason.semFor .wgsl) (Program.issues p) = true) :
    (p.toWgsl name).noConstArith = true := by
  simp only [Program.issues, clearOf_append, Bool.and_eq_true] at h
  simp only [Wgsl.U32FnDef.noConstArith, Ir.Program.toWgsl,
    stmtsToWgsl_noConstArith_of _ h.1.1.1.1.1, Expr.toWgsl_noConstArith_of p.result h.1.1.1.1.2,
    Bool.and_self]

end TargetCapabilities
