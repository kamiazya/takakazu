import Evidentc.Backend.Capability
import Evidentc.Backend.RustLegal
import Evidentc.Backend.WgslLegal

/-!
# The second family: programs of several result words

`Evidentc.Ir.ArrayProgram` shares the expressions and statements of `Ir.Program` and has two
checks of its own: `ArrayProgram.checked`, before the lowerings that return `[u32; N]` and
`array<u32, N>`, and `ArrayProgram.inPlaceChecked`, before the lowerings that update a state
array in place. Both are split here as the `u32` check is in `Evidentc.Backend.Split`: the
issues of the body and of every result are those of the first family, and the family adds its
own reasons, `Reason.wgslEmptyArray` (WGSL's array type needs an element; Rust's `[u32; 0]` is
a type), `Reason.stateArity` and `Reason.stateNameCaptured` (every target, `Scope.ir`).

`ArrayProgram.checked_iff_split` and `ArrayProgram.inPlaceChecked_iff_split` prove that each
existing check is exactly the conjunction of the IR validity and the two targets' legality.

Which reasons a lowering theorem needs depends on the family, not on the reason alone: the
WGSL AST semantics of the array functions (`Wgsl.ArrayFnDef.eval`, `Wgsl.InPlaceFnDef.run`)
gives no value to a function that declares a name twice or with a parameter's name, while that
of `Wgsl.U32FnDef` does. So `Reason.wgslRedeclaration`, tool-only for the first family, is
needed here (`Reason.arraySemFor`), and `ArrayDifference.wgslRedeclaration_needed` shows it with a
counterexample. The lowering theorems of this module take as hypothesis only the absence of
the issues that `Reason.arraySemFor` selects for the target; the corollaries `_of_legal` take
`ArrayProgram.legalFor`, the IR validity and the target's own legality.

`ArrayProgram.rustLower?` and `ArrayProgram.wgslLower?` are per-target checked lowerings of
the family: they accept what is legal for their target, under a function name without issue
for it (`nameIssuesFor`, since they print the name verbatim), and otherwise report the issues
that apply to it: the program's, followed by the name's. What they emit has a lower snake case
name (`ArrayProgram.rustLower?_isLowerSnake`). They are not `legalize`, which stays typed on
`Ir.Program`.
-/

namespace Evidentc.Backend

open Evidentc Evidentc.Ir

/-! ## The split -/

/-- The issues of a list of expressions, in order. -/
def exprsIssues (es : List Ir.Expr) : List Issue := es.flatMap Expr.issues

theorem all_checked_iff (es : List Ir.Expr) :
    es.all Ir.Expr.checked = true ↔ exprsIssues es = [] := by
  simp only [List.all_eq_true, exprsIssues, List.flatMap_eq_nil_iff, Expr.checked_iff_issues]

/-- The issues of a program of several result words, in the order of `ArrayProgram.checked`'s
conjuncts: of its statements and results, an empty list of results (WGSL's array type), its
declarations (WGSL's redeclaration rule), its names, the values its bindings write (Rust's
lints) and its scope. -/
def ArrayProgram.issues (p : Ir.ArrayProgram) : List Issue :=
  stmtsIssues p.body ++ exprsIssues p.results ++
    need (!p.results.isEmpty) [⟨.results, .wgslEmptyArray⟩] ++
    need (decide (declNames p.body).Nodup && (declNames p.body).all (!p.params.contains ·))
      [⟨.bindings, .wgslRedeclaration⟩] ++
    nameIssues (p.params ++ declNames p.body) ++
    need p.valuesRead [⟨.bindings, .rustUnusedValue⟩] ++
    need (Ir.inScope p.params [] (fun vs => p.results.all (·.within vs)) p.body)
      [⟨.names, .nameOutOfScope⟩]

/-- The issues of the state array of an update in place named `state`. -/
def ArrayProgram.stateIssues (p : Ir.ArrayProgram) (state : String) : List Issue :=
  need (p.results.length == p.params.length) [⟨.state, .stateArity⟩] ++
    need (!p.params.contains state && !(declNames p.body).contains state)
      [⟨.state, .stateNameCaptured⟩] ++
    need (Target.isLowerSnake state) [⟨.state, .nameNotLowerSnake⟩] ++
    need (rustNameFree state) [⟨.state, .rustKeyword⟩] ++
    need (wgslNameFree state) [⟨.state, .wgslReservedName⟩]

/-- The issues of an update in place: those of the program and of its state array. -/
def ArrayProgram.inPlaceIssues (p : Ir.ArrayProgram) (state : String) : List Issue :=
  ArrayProgram.issues p ++ ArrayProgram.stateIssues p state

/-- No issue of every target. -/
def ArrayProgram.irValid (p : Ir.ArrayProgram) : Bool :=
  clearOf (·.scope.is .ir) (ArrayProgram.issues p)
/-- No issue of Rust's own (including those of Rust and WGSL). -/
def ArrayProgram.rustLegal (p : Ir.ArrayProgram) : Bool :=
  clearOf (·.scope.is .rust) (ArrayProgram.issues p)
/-- No issue of WGSL's own (including those of Rust and WGSL). -/
def ArrayProgram.wgslLegal (p : Ir.ArrayProgram) : Bool :=
  clearOf (·.scope.is .wgsl) (ArrayProgram.issues p)

/-- The existing check holds exactly when the program has no issue. -/
theorem ArrayProgram.checked_iff_issues (p : Ir.ArrayProgram) :
    p.checked = true ↔ ArrayProgram.issues p = [] := by
  simp only [Ir.ArrayProgram.checked_eq, ArrayProgram.issues, Bool.and_eq_true,
    List.append_eq_nil_iff, need_eq_nil, stmtsChecked_iff_issues, all_checked_iff,
    all_validName_iff, and_assoc]

/-- **H6 for `ArrayProgram.checked`.** The check is the conjunction of the IR validity and the
two targets' legality. -/
theorem ArrayProgram.checked_iff_split (p : Ir.ArrayProgram) :
    p.checked = true ↔ ArrayProgram.irValid p = true ∧ ArrayProgram.rustLegal p = true ∧
      ArrayProgram.wgslLegal p = true := by
  rw [ArrayProgram.checked_iff_issues, eq_nil_iff_clear]
  rfl

/-- The existing in-place check holds exactly when the update has no issue. -/
theorem ArrayProgram.inPlaceChecked_iff_issues (p : Ir.ArrayProgram) (state : String) :
    p.inPlaceChecked state = true ↔ ArrayProgram.inPlaceIssues p state = [] := by
  simp only [Ir.ArrayProgram.inPlaceChecked, ArrayProgram.inPlaceIssues,
    ArrayProgram.stateIssues, Bool.and_eq_true, List.append_eq_nil_iff, need_eq_nil,
    ArrayProgram.checked_iff_issues, validName_eq, and_assoc]

/-- **H6 for `ArrayProgram.inPlaceChecked`.** The in-place check is the conjunction of the IR
validity and the two targets' legality of the update. -/
theorem ArrayProgram.inPlaceChecked_iff_split (p : Ir.ArrayProgram) (state : String) :
    p.inPlaceChecked state = true ↔
      clearOf (·.scope.is .ir) (ArrayProgram.inPlaceIssues p state) = true ∧
      clearOf (·.scope.is .rust) (ArrayProgram.inPlaceIssues p state) = true ∧
      clearOf (·.scope.is .wgsl) (ArrayProgram.inPlaceIssues p state) = true := by
  rw [ArrayProgram.inPlaceChecked_iff_issues, eq_nil_iff_clear]

/-! ## Legality for one target -/

/-- No issue that applies to `t`. -/
def ArrayProgram.legalFor (t : Target) (p : Ir.ArrayProgram) : Bool :=
  clearOf (·.appliesTo t) (ArrayProgram.issues p)

/-- No issue of the update in place that applies to `t`. -/
def ArrayProgram.inPlaceLegalFor (t : Target) (p : Ir.ArrayProgram) (state : String) : Bool :=
  clearOf (·.appliesTo t) (ArrayProgram.inPlaceIssues p state)

theorem ArrayProgram.legalFor_rust (p : Ir.ArrayProgram) :
    ArrayProgram.legalFor .rust p = true ↔
      ArrayProgram.irValid p = true ∧ ArrayProgram.rustLegal p = true :=
  clearOf_appliesTo .rust _

theorem ArrayProgram.legalFor_wgsl (p : Ir.ArrayProgram) :
    ArrayProgram.legalFor .wgsl p = true ↔
      ArrayProgram.irValid p = true ∧ ArrayProgram.wgslLegal p = true :=
  clearOf_appliesTo .wgsl _

/-- The reasons that the lowering theorems of this family need for target `t`: those of the
first family (`Reason.semFor`) and, because the WGSL AST semantics of the array functions
models it, WGSL's redeclaration rule. -/
def Reason.arraySemFor (t : Target) (r : Reason) : Bool :=
  r.semFor t || (r.appliesTo t && r == .wgslRedeclaration)

theorem arraySemReady_of_legalFor (t : Target) {l : List Issue}
    (h : clearOf (·.appliesTo t) l = true) : clearOf (Reason.arraySemFor t) l = true :=
  clearOf_mono (fun r hr => by
    simp only [Reason.arraySemFor, Reason.semFor, Bool.or_eq_true, Bool.and_eq_true] at hr
    rcases hr with hr | hr
    · exact hr.1
    · exact hr.1) h

theorem semFor_of_arraySemFor (t : Target) {l : List Issue}
    (h : clearOf (Reason.arraySemFor t) l = true) : clearOf (Reason.semFor t) l = true :=
  clearOf_mono (fun r hr => by simp [Reason.arraySemFor, hr]) h

/-! ## Rust -/

theorem exprs_toRust_mapM_of (env : Ir.Env) : ∀ es : List Ir.Expr,
    clearOf (Reason.semFor .rust) (exprsIssues es) = true →
      (es.map Ir.Expr.toRust).mapM (Rust.Expr.eval env) = es.mapM (Ir.Expr.eval env)
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsIssues, List.flatMap_cons, clearOf_append, Bool.and_eq_true] at h
    simp only [List.map_cons, List.mapM_cons, Expr.toRust_eval_of env e h.1,
      exprs_toRust_mapM_of env es h.2]

theorem stmtsToRust_mapM_of (ss : List Ir.Stmt)
    (h : clearOf (Reason.semFor .rust) (stmtsIssues ss) = true) (env : Ir.Env)
    (xs : List Ir.Expr) (hx : clearOf (Reason.semFor .rust) (exprsIssues xs) = true) :
    (Rust.execStmts env (Ir.stmtsToRust ss)).bind
        (fun r => (xs.map Ir.Expr.toRust).mapM (·.eval r)) =
      (Ir.execStmts env ss).bind (fun r => xs.mapM (·.eval r)) := by
  rw [stmtsToRust_exec_of ss h env, ← Ir.execLet_bind_mapM]
  congr 1
  funext r
  exact exprs_toRust_mapM_of r xs hx

/-- **H7 for Rust, returned array.** For every program with no issue that the lowering
theorems of this family need for Rust, the Rust AST lowered by the shared
`Ir.ArrayProgram.toRust` returns the words the program returns, on every list of arguments. -/
theorem ArrayProgram.toRust_eval_of (name : String) (p : Ir.ArrayProgram)
    (h : clearOf (Reason.arraySemFor .rust) (ArrayProgram.issues p) = true)
    (args : List (BitVec 32)) : (p.toRust name).eval args = p.eval args := by
  have h' := semFor_of_arraySemFor .rust h
  simp only [ArrayProgram.issues, clearOf_append, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨hb, hr⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h'
  -- Decide the condition before `toRust` is unfolded: unfolding it only in the condition of
  -- the Rust `if` (and not in its `Decidable` instance) leaves a term that is not type-correct.
  unfold Rust.ArrayFnDef.eval Ir.ArrayProgram.eval
  by_cases hc : p.params.Nodup ∧ args.length = p.params.length
  · have hc' : (p.toRust name).params.Nodup ∧ args.length = (p.toRust name).params.length := hc
    rw [if_pos hc', if_pos hc]
    exact stmtsToRust_mapM_of p.body hb _ p.results hr
  · have hc' : ¬((p.toRust name).params.Nodup ∧ args.length = (p.toRust name).params.length) := hc
    rw [if_neg hc', if_neg hc]

theorem ArrayProgram.toRust_eval_of_legal (name : String) (p : Ir.ArrayProgram)
    (h : ArrayProgram.legalFor .rust p = true) (args : List (BitVec 32)) :
    (p.toRust name).eval args = p.eval args :=
  ArrayProgram.toRust_eval_of name p (arraySemReady_of_legalFor .rust h) args

/-- **H7 for Rust, in place.** For every update with no issue that the lowering theorems of
this family need for Rust, the Rust function lowered by the shared `Ir.ArrayProgram.toRustInPlace`
leaves in every array the words the program returns on its words. -/
theorem ArrayProgram.toRustInPlace_run_of (name state : String) (p : Ir.ArrayProgram)
    (h : clearOf (Reason.arraySemFor .rust) (ArrayProgram.inPlaceIssues p state) = true)
    (s : List (BitVec 32)) : (p.toRustInPlace name state).run s = p.eval s := by
  simp only [ArrayProgram.inPlaceIssues, clearOf_append, Bool.and_eq_true] at h
  obtain ⟨hp, hs⟩ := h
  have h' := semFor_of_arraySemFor .rust hp
  simp only [ArrayProgram.issues, clearOf_append, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨hb, hr⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h'
  simp only [ArrayProgram.stateIssues, clearOf_append, clearOf_need, clearOf_cons, clearOf_nil,
    Reason.arraySemFor, Reason.semFor, Reason.appliesTo, Reason.scope, Reason.semantic,
    Scope.is, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨hlen, hcap⟩, -⟩, -⟩, -⟩ := hs
  simp at hlen hcap
  obtain ⟨hsp, hsd⟩ := hcap
  simp only [Rust.InPlaceFnDef.run, Ir.ArrayProgram.eval, Ir.ArrayProgram.toRustInPlace,
    List.length_map, Ir.declNames_stmtsToRust]
  by_cases hq : p.params.Nodup ∧ s.length = p.params.length
  · rw [if_pos ⟨hq.1, hq.2, hlen, hsp, hsd⟩, if_pos hq]
    exact stmtsToRust_mapM_of p.body hb _ p.results hr
  · rw [if_neg (fun h' => hq ⟨h'.1, h'.2.1⟩), if_neg hq]

theorem ArrayProgram.toRustInPlace_run_of_legal (name state : String) (p : Ir.ArrayProgram)
    (h : ArrayProgram.inPlaceLegalFor .rust p state = true) (s : List (BitVec 32)) :
    (p.toRustInPlace name state).run s = p.eval s :=
  ArrayProgram.toRustInPlace_run_of name state p (arraySemReady_of_legalFor .rust h) s

/-! ## WGSL -/

theorem exprs_toWgsl_mapM_of (env : Ir.Env) : ∀ es : List Ir.Expr,
    clearOf (Reason.semFor .wgsl) (exprsIssues es) = true →
      (es.map Ir.Expr.toWgsl).mapM (Wgsl.Expr.eval env) = es.mapM (Ir.Expr.eval env)
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsIssues, List.flatMap_cons, clearOf_append, Bool.and_eq_true] at h
    simp only [List.map_cons, List.mapM_cons, Expr.toWgsl_eval_of env e h.1,
      exprs_toWgsl_mapM_of env es h.2]

theorem stmtsToWgsl_mapM_of (ss : List Ir.Stmt)
    (h : clearOf (Reason.semFor .wgsl) (stmtsIssues ss) = true) (env : Ir.Env)
    (xs : List Ir.Expr) (hx : clearOf (Reason.semFor .wgsl) (exprsIssues xs) = true) :
    (Wgsl.execStmts env (Ir.stmtsToWgsl ss)).bind
        (fun r => (xs.map Ir.Expr.toWgsl).mapM (·.eval r)) =
      (Ir.execStmts env ss).bind (fun r => xs.mapM (·.eval r)) := by
  rw [stmtsToWgsl_exec_of ss h env, ← Ir.execLet_bind_mapM]
  congr 1
  funext r
  exact exprs_toWgsl_mapM_of r xs hx

/-- The parts of the program issues that the WGSL array semantics needs. -/
theorem ArrayProgram.wgsl_parts {p : Ir.ArrayProgram}
    (h : clearOf (Reason.arraySemFor .wgsl) (ArrayProgram.issues p) = true) :
    clearOf (Reason.semFor .wgsl) (stmtsIssues p.body) = true ∧
      clearOf (Reason.semFor .wgsl) (exprsIssues p.results) = true ∧ p.results ≠ [] ∧
      (declNames p.body).Nodup ∧ (∀ n ∈ declNames p.body, n ∉ p.params) := by
  have h' := semFor_of_arraySemFor .wgsl h
  simp only [ArrayProgram.issues, clearOf_append, Bool.and_eq_true] at h' h
  obtain ⟨⟨⟨⟨⟨⟨hb, hr⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h'
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hne⟩, hnd⟩, -⟩, -⟩, -⟩ := h
  simp only [clearOf_need, clearOf_cons, clearOf_nil, Reason.arraySemFor, Reason.semFor,
    Reason.appliesTo, Reason.scope, Reason.semantic, Scope.is, Bool.or_false, Bool.or_true,
    Bool.and_true, Bool.true_and, Bool.not_true, Bool.and_false, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', beq_self_eq_true,
    Bool.false_eq_true, or_false] at hne hnd
  refine ⟨hb, hr, by simpa using hne, hnd.1, fun n hn hp => ?_⟩
  have := hnd.2 n hn
  simp [hp] at this

/-- **H7 for WGSL, returned array.** For every program with no issue that the lowering
theorems of this family need for WGSL, the WGSL AST lowered by the shared
`Ir.ArrayProgram.toWgsl` returns the words the program returns, on every list of arguments. -/
theorem ArrayProgram.toWgsl_eval_of (name : String) (p : Ir.ArrayProgram)
    (h : clearOf (Reason.arraySemFor .wgsl) (ArrayProgram.issues p) = true)
    (args : List (BitVec 32)) : (p.toWgsl name).eval args = p.eval args := by
  obtain ⟨hb, hr, hne, hnd, hdp⟩ := ArrayProgram.wgsl_parts h
  have hne' : p.results.map Ir.Expr.toWgsl ≠ [] := by simpa using hne
  simp only [Wgsl.ArrayFnDef.eval, Ir.ArrayProgram.eval, Ir.ArrayProgram.toWgsl,
    Ir.declNames_stmtsToWgsl]
  by_cases hp : p.params.Nodup ∧ args.length = p.params.length
  · rw [if_pos ⟨hp.1, hp.2, hne', hnd, hdp⟩, if_pos hp]
    exact stmtsToWgsl_mapM_of p.body hb _ p.results hr
  · rw [if_neg (fun h' => hp ⟨h'.1, h'.2.1⟩), if_neg hp]

theorem ArrayProgram.toWgsl_eval_of_legal (name : String) (p : Ir.ArrayProgram)
    (h : ArrayProgram.legalFor .wgsl p = true) (args : List (BitVec 32)) :
    (p.toWgsl name).eval args = p.eval args :=
  ArrayProgram.toWgsl_eval_of name p (arraySemReady_of_legalFor .wgsl h) args

/-- **H7 for WGSL, in place.** For every update with no issue that the lowering theorems of
this family need for WGSL, the WGSL function lowered by the shared
`Ir.ArrayProgram.toWgslInPlace` leaves in every array the words the program returns on its
words. -/
theorem ArrayProgram.toWgslInPlace_run_of (name state : String) (p : Ir.ArrayProgram)
    (h : clearOf (Reason.arraySemFor .wgsl) (ArrayProgram.inPlaceIssues p state) = true)
    (s : List (BitVec 32)) : (p.toWgslInPlace name state).run s = p.eval s := by
  simp only [ArrayProgram.inPlaceIssues, clearOf_append, Bool.and_eq_true] at h
  obtain ⟨hp, hs⟩ := h
  obtain ⟨hb, hr, hne, hnd, hdp⟩ := ArrayProgram.wgsl_parts hp
  simp only [ArrayProgram.stateIssues, clearOf_append, clearOf_need, clearOf_cons, clearOf_nil,
    Reason.arraySemFor, Reason.semFor, Reason.appliesTo, Reason.scope, Reason.semantic,
    Scope.is, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨hlen, hcap⟩, -⟩, -⟩, -⟩ := hs
  simp at hlen hcap
  obtain ⟨hsp, hsd⟩ := hcap
  have hpne : p.params ≠ [] := by
    intro he
    rw [he, List.length_nil, List.length_eq_zero_iff] at hlen
    exact hne hlen
  simp only [Wgsl.InPlaceFnDef.run, Ir.ArrayProgram.eval, Ir.ArrayProgram.toWgslInPlace,
    List.length_map, Ir.declNames_stmtsToWgsl]
  by_cases hq : p.params.Nodup ∧ s.length = p.params.length
  · rw [if_pos ⟨hq.1, hq.2, hlen, hpne, hsp, hsd, hnd, hdp⟩, if_pos hq]
    exact stmtsToWgsl_mapM_of p.body hb _ p.results hr
  · rw [if_neg (fun h' => hq ⟨h'.1, h'.2.1⟩), if_neg hq]

theorem ArrayProgram.toWgslInPlace_run_of_legal (name state : String) (p : Ir.ArrayProgram)
    (h : ArrayProgram.inPlaceLegalFor .wgsl p state = true) (s : List (BitVec 32)) :
    (p.toWgslInPlace name state).run s = p.eval s :=
  ArrayProgram.toWgslInPlace_run_of name state p (arraySemReady_of_legalFor .wgsl h) s

theorem exprs_toWgsl_noConstArith_of (es : List Ir.Expr)
    (h : clearOf (Reason.semFor .wgsl) (exprsIssues es) = true) :
    (es.map Ir.Expr.toWgsl).all (·.noConstArith) = true := by
  simp only [exprsIssues, clearOf_iff, List.mem_flatMap] at h
  simp only [List.all_eq_true, List.mem_map]
  rintro _ ⟨e, he, rfl⟩
  exact Expr.toWgsl_noConstArith_of e ((clearOf_iff _ _).mpr fun i hi => h i ⟨e, he, hi⟩)

/-- For every program with no issue that WGSL's semantics needs, no `+`, `-`, `*` or `/` of
the lowered WGSL AST, returned array or in place, is a const-expression. -/
theorem ArrayProgram.toWgsl_noConstArith_of (name state : String) (p : Ir.ArrayProgram)
    (h : clearOf (Reason.semFor .wgsl) (ArrayProgram.issues p) = true) :
    (p.toWgsl name).noConstArith = true ∧ (p.toWgslInPlace name state).noConstArith = true := by
  simp only [ArrayProgram.issues, clearOf_append, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hr⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp only [Wgsl.ArrayFnDef.noConstArith, Wgsl.InPlaceFnDef.noConstArith,
    Ir.ArrayProgram.toWgsl, Ir.ArrayProgram.toWgslInPlace, stmtsToWgsl_noConstArith_of _ hb,
    exprs_toWgsl_noConstArith_of _ hr, Bool.and_self, and_self]

/-! ## The table of reasons -/

theorem exprsIssues_table : ∀ es : List Ir.Expr, inTable (exprsIssues es) = true
  | [] => rfl
  | e :: es => by
    simp only [exprsIssues, List.flatMap_cons, inTable_append, Expr.issues_table e,
      Bool.true_and]
    exact exprsIssues_table es

/-- Every issue of every update in place, and so of every program of the family, has a reason
that `opReasons` lists for its operation: the declaration check covers this family too. -/
theorem ArrayProgram.inPlaceIssues_table (p : Ir.ArrayProgram) (state : String) :
    inTable (ArrayProgram.inPlaceIssues p state) = true := by
  have := stmtsIssues_table p.body
  have := exprsIssues_table p.results
  simp (config := {decide := true}) only [ArrayProgram.inPlaceIssues, ArrayProgram.issues,
    ArrayProgram.stateIssues, nameIssues, inTable_append, inTable_need, inTable_cons,
    inTable_nil, opReasons, Bool.or_true, Bool.and_true, Bool.true_and, Bool.and_self]
  simp [*]

/-! ## Per-target checked lowerings -/

/-- The issues of the program that apply to `t`. -/
def ArrayProgram.issuesFor (t : Target) (p : Ir.ArrayProgram) : List Issue :=
  (ArrayProgram.issues p).filter (·.reason.appliesTo t)

/-- The Rust lowering of a program legal for Rust with a function name without issue for
Rust, or the issues that apply to Rust: the program's, followed by the name's. -/
def ArrayProgram.rustLower? (name : String) (p : Ir.ArrayProgram) :
    Except (List Issue) Rust.ArrayFnDef :=
  if ArrayProgram.legalFor .rust p then
    if nameIssuesFor .rust name = [] then .ok (p.toRust name) else .error (nameIssuesFor .rust name)
  else .error (ArrayProgram.issuesFor .rust p ++ nameIssuesFor .rust name)

/-- The WGSL lowering of a program legal for WGSL with a function name without issue for
WGSL, or the issues that apply to WGSL: the program's, followed by the name's. -/
def ArrayProgram.wgslLower? (name : String) (p : Ir.ArrayProgram) :
    Except (List Issue) Wgsl.ArrayFnDef :=
  if ArrayProgram.legalFor .wgsl p then
    if nameIssuesFor .wgsl name = [] then .ok (p.toWgsl name) else .error (nameIssuesFor .wgsl name)
  else .error (ArrayProgram.issuesFor .wgsl p ++ nameIssuesFor .wgsl name)

/-- What the Rust lowering emits has a function name without issue for Rust. -/
theorem ArrayProgram.rustLower?_name {name : String} {p : Ir.ArrayProgram} {f : Rust.ArrayFnDef}
    (hf : ArrayProgram.rustLower? name p = .ok f) : nameIssuesFor .rust name = [] := by
  unfold ArrayProgram.rustLower? at hf
  split at hf
  · split at hf
    · assumption
    · cases hf
  · cases hf

/-- What the WGSL lowering emits has a function name without issue for WGSL. -/
theorem ArrayProgram.wgslLower?_name {name : String} {p : Ir.ArrayProgram} {f : Wgsl.ArrayFnDef}
    (hf : ArrayProgram.wgslLower? name p = .ok f) : nameIssuesFor .wgsl name = [] := by
  unfold ArrayProgram.wgslLower? at hf
  split at hf
  · split at hf
    · assumption
    · cases hf
  · cases hf

/-- What the Rust lowering emits has a lower snake case ASCII function name. -/
theorem ArrayProgram.rustLower?_isLowerSnake {name : String} {p : Ir.ArrayProgram}
    {f : Rust.ArrayFnDef} (hf : ArrayProgram.rustLower? name p = .ok f) :
    Target.isLowerSnake name = true :=
  isLowerSnake_of_nameIssuesFor (ArrayProgram.rustLower?_name hf)

/-- What the WGSL lowering emits has a lower snake case ASCII function name. -/
theorem ArrayProgram.wgslLower?_isLowerSnake {name : String} {p : Ir.ArrayProgram}
    {f : Wgsl.ArrayFnDef} (hf : ArrayProgram.wgslLower? name p = .ok f) :
    Target.isLowerSnake name = true :=
  isLowerSnake_of_nameIssuesFor (ArrayProgram.wgslLower?_name hf)

theorem ArrayProgram.rustLower?_eval {name : String} {p : Ir.ArrayProgram} {f : Rust.ArrayFnDef}
    (hf : ArrayProgram.rustLower? name p = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args := by
  unfold ArrayProgram.rustLower? at hf
  split at hf
  · next h =>
    split at hf
    · cases hf
      exact ArrayProgram.toRust_eval_of_legal name p h args
    · cases hf
  · cases hf

theorem ArrayProgram.wgslLower?_eval {name : String} {p : Ir.ArrayProgram} {f : Wgsl.ArrayFnDef}
    (hf : ArrayProgram.wgslLower? name p = .ok f) (args : List (BitVec 32)) :
    f.eval args = p.eval args := by
  unfold ArrayProgram.wgslLower? at hf
  split at hf
  · next h =>
    split at hf
    · cases hf
      exact ArrayProgram.toWgsl_eval_of_legal name p h args
    · cases hf
  · cases hf

/-- Every issue that a per-target lowering names applies to its target. -/
theorem ArrayProgram.issuesFor_appliesTo {t : Target} {p : Ir.ArrayProgram} {i : Issue}
    (h : i ∈ ArrayProgram.issuesFor t p) : i.reason.appliesTo t = true :=
  (List.mem_filter.mp h).2

/-- A rejection names at least one issue (each applies to the target,
`ArrayProgram.issuesFor_appliesTo`). -/
theorem ArrayProgram.issuesFor_ne_nil {t : Target} {p : Ir.ArrayProgram}
    (h : ArrayProgram.legalFor t p = false) : ArrayProgram.issuesFor t p ≠ [] := by
  intro hnil
  have : ArrayProgram.legalFor t p = true := by
    simp only [ArrayProgram.legalFor, clearOf_iff]
    intro i hi
    cases hr : i.reason.appliesTo t
    · rfl
    · have : i ∈ ArrayProgram.issuesFor t p := List.mem_filter.mpr ⟨hi, hr⟩
      rw [hnil] at this
      cases this
  rw [h] at this
  cases this

/-- With a `Target.validName` function name, a checked program is accepted by both per-target
lowerings, as the shared lowering. -/
theorem ArrayProgram.lower?_of_checked (name : String) {p : Ir.ArrayProgram}
    (hn : Target.validName name = true) (h : p.checked = true) :
    ArrayProgram.rustLower? name p = .ok (p.toRust name) ∧
      ArrayProgram.wgslLower? name p = .ok (p.toWgsl name) := by
  rw [ArrayProgram.checked_iff_issues] at h
  simp [ArrayProgram.rustLower?, ArrayProgram.wgslLower?, ArrayProgram.legalFor, h,
    nameIssuesFor_of_validName hn]

end Evidentc.Backend
