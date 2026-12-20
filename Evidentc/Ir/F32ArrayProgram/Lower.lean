import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.F32ArrayProgram.Defs
import Evidentc.Ir.F32ArrayProgram.Target

/-!
# The lowerings of `F32ArrayProgram` and their theorems

`Ir.F32ArrayProgram.toRust` and `toWgsl` print the statements, the declarations and the results
with the existing lowerings (`Ir.stmtsToRust`, `Ir.FExpr.toRust`, and the WGSL ones). The
theorems are about the ASTs of `Evidentc.Ir.F32ArrayProgram.Target`, and are proven from the
existing ones on statements,
declarations and expressions (`Ir.execStmts_stmtsToRust`, `Ir.execFDecls_toRust`,
`Ir.FExpr.toRust_evalF32`, and the WGSL ones), with `List.mapM` over the results.
-/

namespace Evidentc

/-! ## Rust -/

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRust?`. -/
def Ir.F32ArrayProgram.toRust (name : String) (p : Ir.F32ArrayProgram) : Rust.F32ArrayFnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toRust)
  body := Ir.stmtsToRust p.body
  lets := p.decls.map fun (n, e) => (n, e.toRust)
  results := p.results.map Ir.FExpr.toRust

/-- The lowered results, evaluated after the lowered declarations, have the results' values. -/
theorem Ir.mapM_toRust_evalF32 {F : Type} (ops : Binary32Ops F) {a e : Ir.Env}
    (hv : Ir.Env.vals a = Ir.Env.vals e) (fenv : List (String × F)) :
    ∀ rs : List Ir.FExpr, (∀ r ∈ rs, r.checked = true) →
      (rs.map Ir.FExpr.toRust).mapM (Rust.Expr.evalF32 ops a fenv) =
        rs.mapM (Ir.FExpr.evalWith ops e fenv)
  | [], _ => rfl
  | r :: rs, h => by
    simp only [List.map_cons, List.mapM_cons, r.toRust_evalF32 ops a fenv (h r (List.mem_cons_self ..)),
      Ir.FExpr.evalWith_vals ops hv,
      Ir.mapM_toRust_evalF32 ops hv fenv rs (fun r' h' => h r' (List.mem_cons_of_mem _ h'))]

/-- For every checked program, every binary32 interface `ops` and every list of arguments,
the Rust AST returns the list the IR program returns over `ops`. -/
theorem Ir.F32ArrayProgram.toRust_evalF32 {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32ArrayProgram) (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) :
    (p.toRust name).evalF32 ops args = p.evalWith ops args := by
  obtain ⟨hs, hd, hr⟩ := Ir.F32ArrayProgram.checked_parts h
  simp only [Rust.F32ArrayFnDef.evalF32, Ir.F32ArrayProgram.evalWith, Ir.F32ArrayProgram.toRust,
    List.map_map]
  have hn : List.map ((·.1) ∘ fun (x : String × Ir.Ty) => (x.1, x.2.toRust)) p.params =
      p.params.map (·.1) := rfl
  rw [hn, Ir.bindParams_toRust]
  split
  · cases Ir.bindParams p.params args with
    | none => rfl
    | some ef =>
      show (Rust.execStmts ef.1 _ >>= _) = (Ir.execStmts ef.1 p.body >>= _)
      rw [Ir.execStmts_stmtsToRust _ hs]
      refine Ir.rel_bind_eq (Ir.execLet_rel ef.1 p.body) fun a env hv => ?_
      show (Rust.execLets ops a _ ef.2 >>= _) = (Ir.execFDecls ops env p.decls ef.2 >>= _)
      rw [Ir.execFDecls_toRust ops a _ hd, Ir.execFDecls_vals ops hv]
      cases Ir.execFDecls ops env p.decls ef.2 with
      | none => rfl
      | some fenv => exact Ir.mapM_toRust_evalF32 ops hv fenv p.results hr
  · rfl

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.F32ArrayProgram.checked`. -/
def Ir.F32ArrayProgram.toRust? (name : String) (p : Ir.F32ArrayProgram) :
    Except String Rust.F32ArrayFnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toRust name)
    else .error (Ir.F32Program.uncheckedMessage ++ ", or there is no result")

/-- What `toRust?` emits has a `Target.validName` function name. -/
theorem Ir.F32ArrayProgram.toRust?_validName {name : String} {p} {f}
    (h : Ir.F32ArrayProgram.toRust? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.F32ArrayProgram.toRust? at h; exact h)

theorem Ir.F32ArrayProgram.toRust?_eval {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32ArrayProgram) (f : Rust.F32ArrayFnDef) (hf : p.toRust? name = .ok f)
    (args : List (BitVec 32 ⊕ F)) : f.evalF32 ops args = p.evalWith ops args := by
  unfold Ir.F32ArrayProgram.toRust? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h => cases hf; exact p.toRust_evalF32 ops name h args
  · cases hf

theorem Ir.F32ArrayProgram.toRust?_ok_iff (name : String) (p : Ir.F32ArrayProgram) :
    (∃ f, p.toRust? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.F32ArrayProgram.toRust?
  rw [Target.exists_checkName_ok, and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h; rw [if_pos h]; exact ⟨_, rfl⟩

/-! ## WGSL -/

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgsl?`. -/
def Ir.F32ArrayProgram.toWgsl (name : String) (p : Ir.F32ArrayProgram) : Wgsl.F32ArrayFnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toWgsl)
  body := Ir.stmtsToWgsl p.body
  lets := p.decls.map fun (n, e) => (n, e.toWgsl)
  results := p.results.map Ir.FExpr.toWgsl

theorem Ir.mapM_toWgsl_evalF32 {F : Type} (ops : Binary32Ops F) {a e : Ir.Env}
    (hv : Ir.Env.vals a = Ir.Env.vals e) (fenv : List (String × F)) :
    ∀ rs : List Ir.FExpr, (∀ r ∈ rs, r.checked = true) →
      (rs.map Ir.FExpr.toWgsl).mapM (Wgsl.Expr.evalF32 ops a fenv) =
        rs.mapM (Ir.FExpr.evalWith ops e fenv)
  | [], _ => rfl
  | r :: rs, h => by
    simp only [List.map_cons, List.mapM_cons, r.toWgsl_evalF32 ops a fenv (h r (List.mem_cons_self ..)),
      Ir.FExpr.evalWith_vals ops hv,
      Ir.mapM_toWgsl_evalF32 ops hv fenv rs (fun r' h' => h r' (List.mem_cons_of_mem _ h'))]

/-- For every checked program, every binary32 interface `ops` and every list of arguments,
the WGSL AST returns the list the IR program returns over `ops`. -/
theorem Ir.F32ArrayProgram.toWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32ArrayProgram) (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) :
    (p.toWgsl name).evalF32 ops args = p.evalWith ops args := by
  obtain ⟨hs, hd, hr⟩ := Ir.F32ArrayProgram.checked_parts h
  have hne : p.results.map Ir.FExpr.toWgsl ≠ [] := fun he => by
    simp [Ir.F32ArrayProgram.checked_of_results_nil (List.map_eq_nil_iff.mp he)] at h
  simp only [Wgsl.F32ArrayFnDef.evalF32, Ir.F32ArrayProgram.evalWith, Ir.F32ArrayProgram.toWgsl,
    List.map_map]
  have hn : List.map ((·.1) ∘ fun (x : String × Ir.Ty) => (x.1, x.2.toWgsl)) p.params =
      p.params.map (·.1) := rfl
  rw [hn, Ir.bindParams_toWgsl]
  by_cases hp : (p.params.map (·.1)).Nodup
  · rw [if_pos ⟨hp, hne⟩, if_pos hp]
    cases Ir.bindParams p.params args with
    | none => rfl
    | some ef =>
      show (Wgsl.execStmts ef.1 _ >>= _) = (Ir.execStmts ef.1 p.body >>= _)
      rw [Ir.execStmts_stmtsToWgsl _ hs]
      refine Ir.rel_bind_eq (Ir.execLet_rel ef.1 p.body) fun a env hv => ?_
      show (Wgsl.execLets ops a _ ef.2 >>= _) = (Ir.execFDecls ops env p.decls ef.2 >>= _)
      rw [Ir.execFDecls_toWgsl ops a _ hd, Ir.execFDecls_vals ops hv]
      cases Ir.execFDecls ops env p.decls ef.2 with
      | none => rfl
      | some fenv => exact Ir.mapM_toWgsl_evalF32 ops hv fenv p.results hr
  · rw [if_neg (fun h' => hp h'.1), if_neg hp]

/-- In the WGSL AST lowered from a checked program, no `+`, `-`, `*`, `/`, `sqrt`, `trunc` or
`floor` is a const-expression. -/
theorem Ir.F32ArrayProgram.toWgsl_noConstArith (name : String) (p : Ir.F32ArrayProgram)
    (h : p.checked = true) : (p.toWgsl name).noConstArith = true := by
  obtain ⟨hs, hd, hr⟩ := Ir.F32ArrayProgram.checked_parts h
  simp only [Wgsl.F32ArrayFnDef.noConstArith, Ir.F32ArrayProgram.toWgsl, Bool.and_eq_true,
    List.all_eq_true, List.mem_map]
  refine ⟨⟨Ir.stmtsToWgsl_noConstArith _ hs, ?_⟩, ?_⟩
  · rintro _ ⟨⟨n, e⟩, he, rfl⟩
    exact e.toWgsl_noConstArith (hd _ he)
  · rintro _ ⟨r, hm, rfl⟩
    exact r.toWgsl_noConstArith (hr r hm)

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.F32ArrayProgram.checked`. -/
def Ir.F32ArrayProgram.toWgsl? (name : String) (p : Ir.F32ArrayProgram) :
    Except String Wgsl.F32ArrayFnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toWgsl name)
    else .error (Ir.F32Program.uncheckedMessage ++ ", or there is no result")

/-- What `toWgsl?` emits has a `Target.validName` function name. -/
theorem Ir.F32ArrayProgram.toWgsl?_validName {name : String} {p} {f}
    (h : Ir.F32ArrayProgram.toWgsl? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.F32ArrayProgram.toWgsl? at h; exact h)

theorem Ir.F32ArrayProgram.toWgsl?_eval {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32ArrayProgram) (f : Wgsl.F32ArrayFnDef) (hf : p.toWgsl? name = .ok f)
    (args : List (BitVec 32 ⊕ F)) : f.evalF32 ops args = p.evalWith ops args := by
  unfold Ir.F32ArrayProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h => cases hf; exact p.toWgsl_evalF32 ops name h args
  · cases hf

theorem Ir.F32ArrayProgram.toWgsl?_noConstArith (name : String) (p : Ir.F32ArrayProgram)
    (f : Wgsl.F32ArrayFnDef) (hf : p.toWgsl? name = .ok f) : f.noConstArith = true := by
  unfold Ir.F32ArrayProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h => cases hf; exact p.toWgsl_noConstArith name h
  · cases hf

theorem Ir.F32ArrayProgram.toWgsl?_ok_iff (name : String) (p : Ir.F32ArrayProgram) :
    (∃ f, p.toWgsl? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.F32ArrayProgram.toWgsl?
  rw [Target.exists_checkName_ok, and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h; rw [if_pos h]; exact ⟨_, rfl⟩


/-! ## Refused function names

The function name is printed verbatim, so the checked lowerings refuse a name that is not
`Target.validName` (`Target.checkName`), before they check the program. Each `example` below
is checked by the kernel, on a program that the lowering accepts with a valid name: a name
that would end the function and start another, the empty name, two keywords and a name with
upper case letters are refused with `Target.invalidNameMessage`, and with a valid name the
checked lowering returns the unchecked one. -/

namespace NameTest

/-- `[x + 3.0, x]` in `f32`. -/
private def addThree : Ir.F32ArrayProgram := ⟨[("x", .f32)], [], [], [.add (.var "x") (.lit 3 0), .var "x"]⟩

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    (match addThree.toRust? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match addThree.toWgsl? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false)) = true := by
  decide +kernel
example : addThree.toRust? "inc" = .ok (addThree.toRust "inc") := rfl
example : addThree.toWgsl? "inc" = .ok (addThree.toWgsl "inc") := rfl

end NameTest

end Evidentc
