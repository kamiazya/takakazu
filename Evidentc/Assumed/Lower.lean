import Evidentc.Assumed.Target
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Lowering programs with assumed calls to Rust and WGSL, correct relative to the assumption

`AProgram.toRust` and `AProgram.toWgsl` lower the library's parts of a program with the
library's lowerings (`Ir.FExpr.toRust`, `Ir.stmtsToRust`, `Ir.Ty.toRust`, and the WGSL ones), and
a call to the target's call of the same operation.

* **H2** `AProgram.toRust_results_iff`, `AProgram.toWgsl_results_iff`: for every checked
  program, every binary32 interface `ops` and every contract `B`, the results of the target
  function under `B` are exactly the results the IR program permits under `B`: the lowering adds
  no result and drops none.
* `AProgram.toRust_sound`, `AProgram.toWgsl_sound`: if the target's contract `B` permits at most
  what the IR's contract `C` permits (`B.Sub C`), every result of the target function under `B`
  is a result that the IR permits under `C`. Read with `B` the target's stated bound: for any
  realization of the call that meets its stated bound, call by call, the lowered program's
  result is one that the IR semantics permits.
* `AProgram.toWgsl_noConstArith`: no `+`, `-`, `*`, `/`, `sqrt` or `trunc` of the WGSL is a
  const-expression.

The proofs reuse the library's lowering theorems (`Ir.FExpr.toRust_evalF32`,
`Ir.bindParams_toRust`, `Ir.execStmts_stmtsToRust`, `Ir.execLet_rel`, `Ir.FExpr.evalWith_vals`
and the WGSL ones) unchanged.

Incubated in experiments/assumed-ops (as `AssumedOps.Lower`, namespace `AssumedOps`).
-/

namespace Evidentc.Assumed

open Evidentc Evidentc.Ir

/-! ## Rust -/

def Decl.toRust : Decl → Rust.Let
  | .core n e => .core n e.toRust
  | .call n op args => .call n op args

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRust?`. -/
def AProgram.toRust (name : String) (p : AProgram) : Rust.FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toRust)
  body := Ir.stmtsToRust p.body
  lets := p.decls.map Decl.toRust
  result := p.result.toRust

section
variable {F : Type} (ops : Binary32Ops F) (B : Contract F)

/-- The lowered bindings run, from an environment with the same names and values, as the
declarations. -/
theorem execLets_toRust {r e : Env} (h : r.vals = e.vals) :
    ∀ (ds : List Decl), (∀ n x, Decl.core n x ∈ ds → x.checked = true) →
      ∀ fenv out : List (String × F),
        Rust.ExecLets ops B r (ds.map Decl.toRust) fenv out ↔ ExecDecls ops B e ds fenv out
  | [], _, fenv, out => by
    constructor
    · intro hl; cases hl; exact .nil _
    · intro hd; cases hd; exact .nil _
  | .core n x :: ds, hc, fenv, out => by
    have hx := hc n x (List.mem_cons_self ..)
    have hds : ∀ n x, Decl.core n x ∈ ds → x.checked = true :=
      fun n x hm => hc n x (List.mem_cons_of_mem _ hm)
    have hv : Evidentc.Rust.Expr.evalF32 ops r fenv x.toRust = x.evalWith ops e fenv := by
      rw [x.toRust_evalF32 ops r fenv hx, FExpr.evalWith_vals ops h]
    constructor
    · intro hl
      cases hl with
      | core he hl => exact .core (hv ▸ he) ((execLets_toRust h ds hds _ out).1 hl)
    · intro hd
      cases hd with
      | core he hd =>
        exact .core (show Evidentc.Rust.Expr.evalF32 ops r fenv x.toRust = _ from hv ▸ he)
          ((execLets_toRust h ds hds _ out).2 hd)
  | .call n op args :: ds, hc, fenv, out => by
    have hds : ∀ n x, Decl.core n x ∈ ds → x.checked = true :=
      fun n x hm => hc n x (List.mem_cons_of_mem _ hm)
    constructor
    · intro hl
      cases hl with
      | call ha hy hl => exact .call ha hy ((execLets_toRust h ds hds _ out).1 hl)
    · intro hd
      cases hd with
      | call ha hy hd => exact .call ha hy ((execLets_toRust h ds hds _ out).2 hd)

/-- **H2 for Rust.** For every checked program, every binary32 interface and every contract
`B`, the Rust function's results under `B` are exactly the results the program permits under
`B`. -/
theorem AProgram.toRust_results_iff (name : String) (p : AProgram) (h : p.checked = true)
    (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toRust name).Results ops B args z ↔ p.Permits ops B args z := by
  have hn : (p.params.map fun (n, t) => (n, t.toRust)).map (·.1) = p.params.map (·.1) := by
    simp [List.map_map]
  have hc := AProgram.checked_core h
  simp only [Rust.FnDef.Results, AProgram.Permits, AProgram.toRust, hn, Ir.bindParams_toRust]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨env, fenv, a, fenv', hb, hs, hl, hr⟩
    rw [Ir.execStmts_stmtsToRust _ (AProgram.checked_body h)] at hs
    have hrel := Ir.execLet_rel env p.body
    rw [hs] at hrel
    generalize hE : execStmts env p.body = E at hrel
    cases hrel with
    | some hv =>
      refine ⟨env, fenv, _, fenv', hb, hE, (execLets_toRust ops B hv p.decls hc _ _).1 hl, ?_⟩
      rw [← FExpr.evalWith_vals ops hv, ← p.result.toRust_evalF32 ops _ _ (AProgram.checked_result h)]
      exact hr
  · rintro ⟨env, fenv, e, fenv', hb, hs, hd, hr⟩
    have hrel := Ir.execLet_rel env p.body
    rw [hs] at hrel
    generalize hA : execLet env p.body = A at hrel
    cases hrel with
    | some hv =>
      refine ⟨env, fenv, _, fenv', hb, ?_, (execLets_toRust ops B hv p.decls hc _ _).2 hd, ?_⟩
      · rw [Ir.execStmts_stmtsToRust _ (AProgram.checked_body h), hA]
      · rw [p.result.toRust_evalF32 ops _ _ (AProgram.checked_result h), FExpr.evalWith_vals ops hv]
        exact hr

/-- **H2 for Rust, relative to the assumption.** If the target's contract `B` permits at most
what the IR's contract `C` permits, every result of the Rust function under `B` is a result
that the program permits under `C`. -/
theorem AProgram.toRust_sound {C : Contract F} (hBC : B.Sub C) (name : String) (p : AProgram)
    (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toRust name).Results ops B args z → p.Permits ops C args z := fun hr =>
  permits_mono ops hBC p args z ((p.toRust_results_iff ops B name h args z).1 hr)

end

/-! ## WGSL -/

def Decl.toWgsl : Decl → Wgsl.Let
  | .core n e => .core n e.toWgsl
  | .call n op args => .call n op args

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgsl?`. -/
def AProgram.toWgsl (name : String) (p : AProgram) : Wgsl.FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toWgsl)
  body := Ir.stmtsToWgsl p.body
  lets := p.decls.map Decl.toWgsl
  result := p.result.toWgsl

section
variable {F : Type} (ops : Binary32Ops F) (B : Contract F)

/-- The lowered bindings run, from an environment with the same names and values, as the
declarations. -/
theorem execLets_toWgsl {r e : Env} (h : r.vals = e.vals) :
    ∀ (ds : List Decl), (∀ n x, Decl.core n x ∈ ds → x.checked = true) →
      ∀ fenv out : List (String × F),
        Wgsl.ExecLets ops B r (ds.map Decl.toWgsl) fenv out ↔ ExecDecls ops B e ds fenv out
  | [], _, fenv, out => by
    constructor
    · intro hl; cases hl; exact .nil _
    · intro hd; cases hd; exact .nil _
  | .core n x :: ds, hc, fenv, out => by
    have hx := hc n x (List.mem_cons_self ..)
    have hds : ∀ n x, Decl.core n x ∈ ds → x.checked = true :=
      fun n x hm => hc n x (List.mem_cons_of_mem _ hm)
    have hv : Evidentc.Wgsl.Expr.evalF32 ops r fenv x.toWgsl = x.evalWith ops e fenv := by
      rw [x.toWgsl_evalF32 ops r fenv hx, FExpr.evalWith_vals ops h]
    constructor
    · intro hl
      cases hl with
      | core he hl => exact .core (hv ▸ he) ((execLets_toWgsl h ds hds _ out).1 hl)
    · intro hd
      cases hd with
      | core he hd =>
        exact .core (show Evidentc.Wgsl.Expr.evalF32 ops r fenv x.toWgsl = _ from hv ▸ he)
          ((execLets_toWgsl h ds hds _ out).2 hd)
  | .call n op args :: ds, hc, fenv, out => by
    have hds : ∀ n x, Decl.core n x ∈ ds → x.checked = true :=
      fun n x hm => hc n x (List.mem_cons_of_mem _ hm)
    constructor
    · intro hl
      cases hl with
      | call ha hy hl => exact .call ha hy ((execLets_toWgsl h ds hds _ out).1 hl)
    · intro hd
      cases hd with
      | call ha hy hd => exact .call ha hy ((execLets_toWgsl h ds hds _ out).2 hd)

/-- **H2 for WGSL.** For every checked program, every binary32 interface and every contract
`B`, the WGSL function's results under `B` are exactly the results the program permits under
`B`. -/
theorem AProgram.toWgsl_results_iff (name : String) (p : AProgram) (h : p.checked = true)
    (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toWgsl name).Results ops B args z ↔ p.Permits ops B args z := by
  have hn : (p.params.map fun (n, t) => (n, t.toWgsl)).map (·.1) = p.params.map (·.1) := by
    simp [List.map_map]
  have hc := AProgram.checked_core h
  simp only [Wgsl.FnDef.Results, AProgram.Permits, AProgram.toWgsl, hn, Ir.bindParams_toWgsl]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨env, fenv, a, fenv', hb, hs, hl, hr⟩
    rw [Ir.execStmts_stmtsToWgsl _ (AProgram.checked_body h)] at hs
    have hrel := Ir.execLet_rel env p.body
    rw [hs] at hrel
    generalize hE : execStmts env p.body = E at hrel
    cases hrel with
    | some hv =>
      refine ⟨env, fenv, _, fenv', hb, hE, (execLets_toWgsl ops B hv p.decls hc _ _).1 hl, ?_⟩
      rw [← FExpr.evalWith_vals ops hv, ← p.result.toWgsl_evalF32 ops _ _ (AProgram.checked_result h)]
      exact hr
  · rintro ⟨env, fenv, e, fenv', hb, hs, hd, hr⟩
    have hrel := Ir.execLet_rel env p.body
    rw [hs] at hrel
    generalize hA : execLet env p.body = A at hrel
    cases hrel with
    | some hv =>
      refine ⟨env, fenv, _, fenv', hb, ?_, (execLets_toWgsl ops B hv p.decls hc _ _).2 hd, ?_⟩
      · rw [Ir.execStmts_stmtsToWgsl _ (AProgram.checked_body h), hA]
      · rw [p.result.toWgsl_evalF32 ops _ _ (AProgram.checked_result h), FExpr.evalWith_vals ops hv]
        exact hr

/-- **H2 for WGSL, relative to the assumption.** If the target's contract `B` permits at most
what the IR's contract `C` permits, every result of the WGSL function under `B` is a result
that the program permits under `C`. -/
theorem AProgram.toWgsl_sound {C : Contract F} (hBC : B.Sub C) (name : String) (p : AProgram)
    (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toWgsl name).Results ops B args z → p.Permits ops C args z := fun hr =>
  permits_mono ops hBC p args z ((p.toWgsl_results_iff ops B name h args z).1 hr)

end

/-- In the WGSL of a checked program, no `+`, `-`, `*`, `/`, `sqrt` or `trunc` is a
const-expression. -/
theorem AProgram.toWgsl_noConstArith (name : String) (p : AProgram) (h : p.checked = true) :
    (p.toWgsl name).noConstArith = true := by
  simp only [Wgsl.FnDef.noConstArith, AProgram.toWgsl, Bool.and_eq_true, List.all_eq_true,
    List.mem_map]
  refine ⟨⟨Ir.stmtsToWgsl_noConstArith _ (AProgram.checked_body h), ?_⟩,
    p.result.toWgsl_noConstArith (AProgram.checked_result h)⟩
  rintro _ ⟨d, hd, rfl⟩
  cases d with
  | core n e => exact e.toWgsl_noConstArith (AProgram.checked_core h n e hd)
  | call => rfl

/-- **H1, the lowerings.** A program without calls lowers to the library's functions: the same
printed text. -/
theorem AProgram.toRust_ofCore (name : String) (q : F32Program) :
    (AProgram.ofCore q).toRust name = Rust.FnDef.ofCore (q.toRust name) := by
  simp only [AProgram.toRust, AProgram.ofCore, Rust.FnDef.ofCore, F32Program.toRust, List.map_map]
  rfl

theorem AProgram.toWgsl_ofCore (name : String) (q : F32Program) :
    (AProgram.ofCore q).toWgsl name = Wgsl.FnDef.ofCore (q.toWgsl name) := by
  simp only [AProgram.toWgsl, AProgram.ofCore, Wgsl.FnDef.ofCore, F32Program.toWgsl, List.map_map]
  rfl

theorem AProgram.print_toRust_ofCore (name : String) (q : F32Program) :
    ((AProgram.ofCore q).toRust name).print = (q.toRust name).print := by
  rw [AProgram.toRust_ofCore, Rust.FnDef.print_ofCore]

theorem AProgram.print_toWgsl_ofCore (name : String) (q : F32Program) :
    ((AProgram.ofCore q).toWgsl name).print = (q.toWgsl name).print := by
  rw [AProgram.toWgsl_ofCore, Wgsl.FnDef.print_ofCore]

/-- The checked lowering to Rust: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `AProgram.checked`. -/
def AProgram.toRust? (name : String) (p : AProgram) : Except String Rust.FnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toRust name)
    else .error ("not checked: " ++ F32Program.uncheckedMessage ++ ", or a call is not unary")

/-- What `toRust?` emits has a `Target.validName` function name. -/
theorem AProgram.toRust?_validName {name : String} {p} {f}
    (h : AProgram.toRust? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold AProgram.toRust? at h; exact h)

/-- The checked lowering to WGSL: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `AProgram.checked`. -/
def AProgram.toWgsl? (name : String) (p : AProgram) : Except String Wgsl.FnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toWgsl name)
    else .error ("not checked: " ++ F32Program.uncheckedMessage ++ ", or a call is not unary")

/-- What `toWgsl?` emits has a `Target.validName` function name. -/
theorem AProgram.toWgsl?_validName {name : String} {p} {f}
    (h : AProgram.toWgsl? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold AProgram.toWgsl? at h; exact h)


/-! ## Refused function names

The function name is printed verbatim, so the checked lowerings refuse a name that is not
`Target.validName` (`Target.checkName`), before they check the program. Each `example` below
is checked by the kernel, on a program that the lowering accepts with a valid name: a name
that would end the function and start another, the empty name, two keywords and a name with
upper case letters are refused with `Target.invalidNameMessage`, and with a valid name the
checked lowering returns the unchecked one. -/

namespace NameTest

/-- `x + 3.0` in `f32`, without calls. -/
private def addThree : AProgram := AProgram.ofCore ⟨[("x", .f32)], [], [], .add (.var "x") (.lit 3 0)⟩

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

end Evidentc.Assumed
