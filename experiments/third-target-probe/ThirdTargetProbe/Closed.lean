import ThirdTargetProbe.Negative

/-!
# What the closed `Adapter` of target-capabilities can and cannot carry for Go

`TargetCapabilities.Adapter` fixes the legality of an adapter to `Program.legalFor t` for a
target `t` of the closed type `Target` (`rust` or `wgsl`). Two facts settle what that means for
Go:

* An `Adapter` with the Go lowering and the Go semantics can be built without changing
  target-capabilities: `goViaWgsl` copies the WGSL backend, and its proof obligation holds
  because every program legal for WGSL is ready for Go (`goReady_of_wgslLegal`): WGSL's
  const-expression reasons exclude Go's constant overflow, and the IR's amount bounds below 32
  exclude Go's count range.
* No `Adapter` carries Go's own legality. Every adapter rejects `x << 40`, which Go defines
  (`adapter_rejects_shiftFar`), and the WGSL copy accepts a program with an unused declaration,
  which the Go compiler rejects (`goViaWgsl_emits_unused`); `Diagnostic` has no constructor for a
  Go reason, so neither `unusedVariable` nor a Go keyword can be reported.
-/

namespace ThirdTargetProbe

open Evidentc TargetCapabilities

/-- The reasons of WGSL's legality that exclude Go's semantic issues. -/
def wgslNeeds : Reason → Bool
  | .shiftAmountRange | .rotationAmountRange | .wgslConstArith | .wgslConstShift => true
  | _ => false

/-- An expression that reads a variable is not a Go constant expression. -/
theorem goConst_of_hasVar : ∀ e : Ir.Expr, e.hasVar = true → goConst e = false
  | .var _, _ => rfl
  | .lit _, h => by simp [Ir.Expr.hasVar] at h
  | .xor a b, h | .and a b, h | .or a b, h | .add a b, h | .sub a b, h | .mul a b, h
  | .rem a b, h | .div a b, h | .shlBy a b, h | .shrBy a b, h => by
    simp only [Ir.Expr.hasVar, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [goConst, goConst_of_hasVar _ h]
  | .not a, h | .shl a _, h | .shr a _, h => by
    simp only [Ir.Expr.hasVar] at h
    simp [goConst, goConst_of_hasVar a h]
  | .rotl _ _, _ | .select _ _ _ _ _, _ => rfl

/-- An expression with no issue of the WGSL reasons above has no Go issue that the Go AST
semantics needs. -/
theorem goIssues_ready_of_wgsl : ∀ e : Ir.Expr, clearOf wgslNeeds (Expr.issues e) = true →
    (Expr.goIssues e).all (!·.reason.semantic) = true
  | .var _, _ | .lit _, _ => rfl
  | .xor a b, h | .and a b, h | .or a b, h | .rem a b, h | .shrBy a b, h => by
    simp only [Expr.issues, Expr.goIssues, clearOf_append, clearOf_need, clearOf_cons,
      clearOf_nil, wgslNeeds, Bool.or_true, Bool.and_true, Bool.not_false, Bool.true_and,
      Bool.and_eq_true, List.all_append] at h ⊢
    exact ⟨goIssues_ready_of_wgsl a (by simp_all), goIssues_ready_of_wgsl b (by simp_all)⟩
  | .div a b, h => by
    simp only [Expr.issues, Expr.goIssues, clearOf_append, clearOf_need, clearOf_cons,
      clearOf_nil, wgslNeeds, Bool.and_eq_true, List.all_append] at h ⊢
    exact ⟨goIssues_ready_of_wgsl a (by simp_all), goIssues_ready_of_wgsl b (by simp_all)⟩
  | .not a, h => goIssues_ready_of_wgsl a (by simpa [Expr.issues] using h)
  | .shl a k, h | .shr a k, h => by
    simp only [Expr.issues, clearOf_append, clearOf_need, clearOf_cons, clearOf_nil, wgslNeeds,
      Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, hv⟩, ha⟩ := h
    have hk' : k < 2 ^ 32 := by omega
    simp [Expr.goIssues, all_needGo, hk', goConst_of_hasVar a hv,
      goIssues_ready_of_wgsl a ha]
  | .add a b, h | .sub a b, h | .mul a b, h | .shlBy a b, h => by
    simp only [Expr.issues, clearOf_append, clearOf_need, clearOf_cons, clearOf_nil, wgslNeeds,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.or_false,
      Bool.or_true, Bool.and_true, Bool.and_eq_true] at h
    simp_all [Expr.goIssues, all_needGo, goConst_of_hasVar a, goIssues_ready_of_wgsl a,
      goIssues_ready_of_wgsl b]
  | .rotl a k, h => by
    simp only [Expr.issues, clearOf_append, clearOf_need, clearOf_cons, clearOf_nil, wgslNeeds,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.or_false,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk' : k < 2 ^ 31 := by omega
    have ha := goIssues_ready_of_wgsl a h.2
    simp [Expr.goIssues, all_needGo, hk']
    simpa [List.all_eq_true] using ha
  | .select _ a b t f, h => by
    simp only [Expr.issues, Expr.goIssues, clearOf_append, clearOf_need, clearOf_cons,
      clearOf_nil, wgslNeeds, Bool.not_false, Bool.and_true, Bool.or_true, Bool.true_and,
      Bool.and_eq_true, List.all_append] at h ⊢
    exact ⟨⟨⟨goIssues_ready_of_wgsl a h.1.1.1, goIssues_ready_of_wgsl b h.1.1.2⟩,
      goIssues_ready_of_wgsl t h.1.2⟩, goIssues_ready_of_wgsl f h.2⟩

mutual
theorem stmtGoIssues_ready_of_wgsl : ∀ s : Ir.Stmt, clearOf wgslNeeds (Stmt.issues s) = true →
    (Stmt.goIssues s).all (!·.reason.semantic) = true
  | .decl _ e, h | .assign _ e, h => goIssues_ready_of_wgsl e (by simpa [Stmt.issues] using h)
  | .loop _ _ body, h => by
    simp only [Stmt.issues, Stmt.goIssues, clearOf_append, Bool.and_eq_true] at h ⊢
    exact stmtsGoIssues_ready_of_wgsl body h.2

theorem stmtsGoIssues_ready_of_wgsl : ∀ ss : List Ir.Stmt,
    clearOf wgslNeeds (stmtsIssues ss) = true → (stmtsGoIssues ss).all (!·.reason.semantic) = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtsIssues, stmtsGoIssues, clearOf_append, List.all_append,
      Bool.and_eq_true] at h ⊢
    exact ⟨stmtGoIssues_ready_of_wgsl s h.1, stmtsGoIssues_ready_of_wgsl ss h.2⟩
end

/-- Every program legal for WGSL is ready for the Go lowering theorem. -/
theorem goReady_of_wgslLegal {p : Ir.Program} (h : Program.legalFor .wgsl p = true) :
    goReady p = true := by
  have hw : clearOf wgslNeeds (Program.issues p) = true :=
    clearOf_mono (fun r hr => by cases r <;> simp_all [wgslNeeds, Reason.appliesTo,
      Reason.scope, Scope.is]) h
  have hs : clearOf goSharedSem (Program.issues p) = true :=
    clearOf_mono (fun r hr => by cases r <;> simp_all [goSharedSem, Reason.appliesTo,
      Reason.scope, Scope.is]) h
  simp only [Program.issues, clearOf_append, Bool.and_eq_true] at hw
  simp only [goReady, hs, Bool.true_and, Program.goIssues, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨stmtsGoIssues_ready_of_wgsl _ hw.1.1.1.1.1, goIssues_ready_of_wgsl _ hw.1.1.1.1.2⟩,
    ?_⟩, ?_⟩, ?_⟩ <;> simp [all_needGo, GoReason.semantic]

/-- An `Adapter` of target-capabilities, unchanged, with the Go lowering and semantics: the WGSL
backend's declarations and legality, and the Go AST. -/
def goViaWgsl : Adapter where
  backend := wgslBackend
  Ast := Go.FnDef
  lower := lowerProgram
  eval := Go.FnDef.eval
  print := Go.FnDef.print
  sound name p h args := lowerProgram_eval_of name p (goReady_of_wgslLegal h) args

/-- No `Adapter`, whatever its target, emits `x << 40`, which Go defines and the Go adapter
emits. -/
theorem adapter_rejects_shiftFar (a : Adapter) (env : List String) (reqs : List Request)
    (name : String) : ∃ ds, a.emit env reqs name Difference.shiftFar = .error ds := by
  have h : Program.legalFor a.backend.target Difference.shiftFar = false := by
    cases a.backend.target <;> decide
  exact ⟨_, Adapter.emit_of_illegal a env reqs name h⟩

/-- The WGSL copy emits the program with an unused declaration, which Go's legality rejects
(and the Go compiler rejects, `go_negative_controls_run`). -/
theorem goViaWgsl_emits_unused :
    goViaWgsl.emit wgslAssumptions [] "unused" Negative.unused =
        .ok (lowerProgram "unused" Negative.unused) ∧
      goLegal Negative.unused = false := by
  refine ⟨Adapter.emit_of_legal goViaWgsl _ _ _ (by decide) (by decide), by decide⟩

end ThirdTargetProbe
