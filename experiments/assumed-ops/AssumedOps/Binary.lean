import AssumedOps.Contract
import Evidentc.Assumed.Lower

/-!
# Assumed operations of two arguments, such as `pow(x, y)`

The library's check of programs with assumed calls (`Evidentc.Assumed.AProgram.checked`) admits
unary calls only, and its printers print a call with its first argument only. Everything else
of the library already reads a call's argument *list*: a contract permits results on a list of
arguments (`Contract.allowed`), the relational semantics of the IR and of the targets looks the
arguments up in order (`ExecDecls`, `Rust.ExecLets`, `Wgsl.ExecLets`), and the lowerings
(`AProgram.toRust`, `AProgram.toWgsl`) copy the list. This module adds, for calls of one or two
arguments, only what the library lacks:

* `checked`: the library's check of `shape`, the library program in which a call `y = op(x)`
  stands for `y = sqrt(x)` (as in the library) and a call `z = op(x, y)` for `z = x + y`, a
  binary core operation of two variables (the same rules on names, scope and reads), and every
  call has as many arguments as its operation's arity, which is 1 or 2 (`arityOk`).
* `rustPrint`, `wgslPrint`: the library's printers, with a call of two arguments printed as
  `x.powf(y)` in Rust (a method with one argument) and `pow(x, y)` in WGSL.
* H2 for checked programs with binary calls: `toRust_results_iff`, `toRust_sound`,
  `toWgsl_results_iff`, `toWgsl_sound`, `toWgsl_noConstArith`, stated as the library's, with
  `checked` in place of `AProgram.checked`. The semantics (`AProgram.Permits`,
  `Rust.FnDef.Results`, `Wgsl.FnDef.Results`) and the lowerings are the library's, unchanged.
* Conservative extension: a program whose calls are all unary passes `checked` exactly when it
  passes the library's check (`checked_eq_of_unary`), and its lowerings print the library's text
  (`print_toRust_of_unary`, `print_toWgsl_of_unary`); its meaning is the library's, since the
  semantics is the same definition.
* `powNative`: `pow` alone, `let p: f32 = x.powf(y); return p;`, checked (`powNative_checked`);
  a negative control: the check refuses a call of `pow` with one argument and one with three, and
  a call of `exp` with two (`refuses_wrong_arity`).

This module depends on Lean core, evident-std and evidentc only.
-/

namespace AssumedOps.Binary

open Evidentc Evidentc.Ir Evidentc.Assumed Evidentc.Template

/-! ## Check -/

/-- What the library's check reads for a declaration: as `Decl.shape`, and for a call
`z = op(x, y)` the declaration `z = x + y`, so that the names, the scope and the reads of a
binary call are checked as those of `+` on two variables. -/
def declShape : Decl → String × FExpr
  | .call n _ [x, y] => (n, .add (.var x) (.var y))
  | d => d.shape

/-- A call has as many arguments as its operation's arity, which is `1` or `2`. -/
def arityOk : Decl → Bool
  | .core _ _ => true
  | .call _ op args => (args.length == 1 || args.length == 2) && op.arity == args.length

/-- The library program that the check reads (`declShape`). -/
def shape (p : AProgram) : F32Program :=
  ⟨p.params, p.body, p.decls.map declShape, p.result⟩

/-- The library's check of `shape`, and every call of arity 1 or 2 (`arityOk`). -/
def checked (p : AProgram) : Bool :=
  (shape p).checked && p.decls.all arityOk

theorem declShape_of_unary :
    ∀ d : Decl, d.arityOk = true → declShape d = d.shape ∧ arityOk d = true
  | .core _ _, _ => ⟨rfl, rfl⟩
  | .call _ _ [_], h => by
    simp only [Decl.arityOk, Bool.and_eq_true, beq_iff_eq] at h
    simp [declShape, Decl.shape, arityOk, h.1]
  | .call _ _ [], h | .call _ _ (_ :: _ :: _), h => by simp [Decl.arityOk] at h

/-- **Conservative extension, the check.** A program whose calls are all unary passes the check
exactly when it passes the library's check. -/
theorem checked_eq_of_unary (p : AProgram) (hu : p.decls.all Decl.arityOk = true) :
    checked p = p.checked := by
  rw [List.all_eq_true] at hu
  have hs : shape p = p.shape := by
    simp only [shape, AProgram.shape, F32Program.mk.injEq, true_and, and_true]
    exact List.map_congr_left fun d hd => (declShape_of_unary d (hu d hd)).1
  have ha : p.decls.all arityOk = true :=
    List.all_eq_true.2 fun d hd => (declShape_of_unary d (hu d hd)).2
  simp only [checked, AProgram.checked, hs, ha, List.all_eq_true.2 hu]

theorem checked_shape {p : AProgram} (h : checked p = true) : (shape p).checked = true := by
  simp only [checked, Bool.and_eq_true] at h
  exact h.1

theorem checked_body {p : AProgram} (h : checked p = true) : stmtsChecked p.body = true :=
  F32Program.checked_body (checked_shape h)

theorem checked_result {p : AProgram} (h : checked p = true) : p.result.checked = true :=
  F32Program.checked_result (checked_shape h)

theorem checked_core {p : AProgram} (h : checked p = true) :
    ∀ n e, Decl.core n e ∈ p.decls → e.checked = true := fun n e hd =>
  F32Program.checked_decls (checked_shape h) (n, e) (List.mem_map.2 ⟨.core n e, hd, rfl⟩)

/-! ## Printers -/

/-- The Rust call `x.op(y)`. -/
def rustCallTemplate : String := "$receiver.$method($arg)"

/-- The text of a binding: as `Rust.Let.text`, and `let z: f32 = x.op(y);` for a call of two
arguments. -/
def rustText : Evidentc.Assumed.Rust.Let → String
  | .call n op [x, y] => fill Evidentc.Rust.letF32Template
      [("name", n), ("type", Evidentc.Rust.Ty.f32.token),
        ("init", fill rustCallTemplate [("receiver", x), ("method", op.rustMethod), ("arg", y)])]
  | l => l.text

/-- The text of the function, as `Rust.FnDef.print` with `rustText`. -/
def rustPrint (f : Evidentc.Assumed.Rust.FnDef) : String :=
  let params := f.params.map fun (p, t) =>
    fill Evidentc.Rust.paramTemplate [("param_name", p), ("param_type", t.token)]
  let line (s : String) : String := fill Evidentc.Rust.stmtLineTemplate [("stmt", s)] ++ "\n"
  fill Evidentc.Rust.u32FnTemplate [("fn_name", f.name),
    ("params", Evidentc.Rust.paramSeparator.intercalate params),
    ("return_type", Evidentc.Rust.Ty.f32.token),
    ("body", Evidentc.Rust.bodyText f.body ++ String.join ((f.lets.map rustText).map line)),
    ("result", f.result.print)]

/-- The WGSL call `op(x, y)`. -/
def wgslCallTemplate : String := "$func($first, $second)"

/-- The text of a binding: as `Wgsl.Let.text`, and `let z: f32 = op(x, y);` for a call of two
arguments. -/
def wgslText : Evidentc.Assumed.Wgsl.Let → String
  | .call n op [x, y] => fill Evidentc.Wgsl.letTemplate
      [("name", n), ("type", Evidentc.Wgsl.Ty.f32.token),
        ("init", fill wgslCallTemplate [("func", op.wgslFn), ("first", x), ("second", y)])]
  | l => l.text

/-- The text of the function, as `Wgsl.FnDef.print` with `wgslText`. -/
def wgslPrint (f : Evidentc.Assumed.Wgsl.FnDef) : String :=
  let line (s : String) : String := fill Evidentc.Wgsl.stmtLineTemplate [("stmt", s)]
  let params := f.params.map fun (p, t) =>
    fill Evidentc.Wgsl.paramTemplate [("param_name", p), ("param_type", t.token)]
  fill Evidentc.Wgsl.u32FnTemplate [("fn_name", f.name),
    ("params", Evidentc.Wgsl.paramSeparator.intercalate params),
    ("return_type", Evidentc.Wgsl.Ty.f32.token),
    ("body", Evidentc.Wgsl.bodyText f.body ++
      String.join ((f.lets.map wgslText).map fun l => line l ++ "\n")),
    ("return", line (fill Evidentc.Wgsl.returnTemplate [("expr", f.result.print)]))]

theorem rustText_of_unary : ∀ d : Decl, d.arityOk = true → rustText d.toRust = d.toRust.text
  | .core _ _, _ | .call _ _ [_], _ => rfl
  | .call _ _ [], h | .call _ _ (_ :: _ :: _), h => by simp [Decl.arityOk] at h

theorem wgslText_of_unary : ∀ d : Decl, d.arityOk = true → wgslText d.toWgsl = d.toWgsl.text
  | .core _ _, _ | .call _ _ [_], _ => rfl
  | .call _ _ [], h | .call _ _ (_ :: _ :: _), h => by simp [Decl.arityOk] at h

/-- **Conservative extension, the Rust printer.** The Rust function of a program whose calls are
all unary prints the library's text. -/
theorem print_toRust_of_unary (name : String) (p : AProgram)
    (hu : p.decls.all Decl.arityOk = true) : rustPrint (p.toRust name) = (p.toRust name).print := by
  rw [List.all_eq_true] at hu
  have h : (p.toRust name).lets.map rustText =
      (p.toRust name).lets.map Evidentc.Assumed.Rust.Let.text := by
    simp only [AProgram.toRust, List.map_map]
    exact List.map_congr_left fun d hd => rustText_of_unary d (hu d hd)
  simp only [rustPrint, Evidentc.Assumed.Rust.FnDef.print, h]

/-- **Conservative extension, the WGSL printer.** The WGSL function of a program whose calls are
all unary prints the library's text. -/
theorem print_toWgsl_of_unary (name : String) (p : AProgram)
    (hu : p.decls.all Decl.arityOk = true) : wgslPrint (p.toWgsl name) = (p.toWgsl name).print := by
  rw [List.all_eq_true] at hu
  have h : (p.toWgsl name).lets.map wgslText =
      (p.toWgsl name).lets.map Evidentc.Assumed.Wgsl.Let.text := by
    simp only [AProgram.toWgsl, List.map_map]
    exact List.map_congr_left fun d hd => wgslText_of_unary d (hu d hd)
  simp only [wgslPrint, Evidentc.Assumed.Wgsl.FnDef.print, h]

/-! ## The lowerings (H2 with calls of two arguments)

The proofs are the library's (`AProgram.toRust_results_iff`, `AProgram.toWgsl_results_iff`,
`AProgram.toWgsl_noConstArith`), with `checked` in place of `AProgram.checked`: they read the
check only through the facts that the statements, the result and every core declaration are
checked (`checked_body`, `checked_result`, `checked_core`). -/

section
variable {F : Type} (ops : Binary32Ops F) (B : Contract F)

/-- **H2 for Rust, calls of one or two arguments.** For every checked program, every binary32
interface and every contract `B`, the Rust function's results under `B` are exactly the results
the program permits under `B`. -/
theorem toRust_results_iff (name : String) (p : AProgram) (h : checked p = true)
    (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toRust name).Results ops B args z ↔ p.Permits ops B args z := by
  have hn : (p.params.map fun (n, t) => (n, t.toRust)).map (·.1) = p.params.map (·.1) := by
    simp [List.map_map]
  have hc := checked_core h
  simp only [Evidentc.Assumed.Rust.FnDef.Results, AProgram.Permits, AProgram.toRust, hn,
    Ir.bindParams_toRust]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨env, fenv, a, fenv', hb, hs, hl, hr⟩
    rw [Ir.execStmts_stmtsToRust _ (checked_body h)] at hs
    have hrel := Ir.execLet_rel env p.body
    rw [hs] at hrel
    generalize hE : execStmts env p.body = E at hrel
    cases hrel with
    | some hv =>
      refine ⟨env, fenv, _, fenv', hb, hE, (execLets_toRust ops B hv p.decls hc _ _).1 hl, ?_⟩
      rw [← FExpr.evalWith_vals ops hv, ← p.result.toRust_evalF32 ops _ _ (checked_result h)]
      exact hr
  · rintro ⟨env, fenv, e, fenv', hb, hs, hd, hr⟩
    have hrel := Ir.execLet_rel env p.body
    rw [hs] at hrel
    generalize hA : execLet env p.body = A at hrel
    cases hrel with
    | some hv =>
      refine ⟨env, fenv, _, fenv', hb, ?_, (execLets_toRust ops B hv p.decls hc _ _).2 hd, ?_⟩
      · rw [Ir.execStmts_stmtsToRust _ (checked_body h), hA]
      · rw [p.result.toRust_evalF32 ops _ _ (checked_result h), FExpr.evalWith_vals ops hv]
        exact hr

/-- **H2 for Rust, calls of one or two arguments, relative to the assumption.** If the target's
contract `B` permits at most what the IR's contract `C` permits, every result of the Rust
function under `B` is a result that the program permits under `C`. -/
theorem toRust_sound {C : Contract F} (hBC : B.Sub C) (name : String) (p : AProgram)
    (h : checked p = true) (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toRust name).Results ops B args z → p.Permits ops C args z := fun hr =>
  permits_mono ops hBC p args z ((toRust_results_iff ops B name p h args z).1 hr)

/-- **H2 for WGSL, calls of one or two arguments.** For every checked program, every binary32
interface and every contract `B`, the WGSL function's results under `B` are exactly the results
the program permits under `B`. -/
theorem toWgsl_results_iff (name : String) (p : AProgram) (h : checked p = true)
    (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toWgsl name).Results ops B args z ↔ p.Permits ops B args z := by
  have hn : (p.params.map fun (n, t) => (n, t.toWgsl)).map (·.1) = p.params.map (·.1) := by
    simp [List.map_map]
  have hc := checked_core h
  simp only [Evidentc.Assumed.Wgsl.FnDef.Results, AProgram.Permits, AProgram.toWgsl, hn,
    Ir.bindParams_toWgsl]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨env, fenv, a, fenv', hb, hs, hl, hr⟩
    rw [Ir.execStmts_stmtsToWgsl _ (checked_body h)] at hs
    have hrel := Ir.execLet_rel env p.body
    rw [hs] at hrel
    generalize hE : execStmts env p.body = E at hrel
    cases hrel with
    | some hv =>
      refine ⟨env, fenv, _, fenv', hb, hE, (execLets_toWgsl ops B hv p.decls hc _ _).1 hl, ?_⟩
      rw [← FExpr.evalWith_vals ops hv, ← p.result.toWgsl_evalF32 ops _ _ (checked_result h)]
      exact hr
  · rintro ⟨env, fenv, e, fenv', hb, hs, hd, hr⟩
    have hrel := Ir.execLet_rel env p.body
    rw [hs] at hrel
    generalize hA : execLet env p.body = A at hrel
    cases hrel with
    | some hv =>
      refine ⟨env, fenv, _, fenv', hb, ?_, (execLets_toWgsl ops B hv p.decls hc _ _).2 hd, ?_⟩
      · rw [Ir.execStmts_stmtsToWgsl _ (checked_body h), hA]
      · rw [p.result.toWgsl_evalF32 ops _ _ (checked_result h), FExpr.evalWith_vals ops hv]
        exact hr

/-- **H2 for WGSL, calls of one or two arguments, relative to the assumption.** If the target's
contract `B` permits at most what the IR's contract `C` permits, every result of the WGSL
function under `B` is a result that the program permits under `C`. -/
theorem toWgsl_sound {C : Contract F} (hBC : B.Sub C) (name : String) (p : AProgram)
    (h : checked p = true) (args : List (BitVec 32 ⊕ F)) (z : F) :
    (p.toWgsl name).Results ops B args z → p.Permits ops C args z := fun hr =>
  permits_mono ops hBC p args z ((toWgsl_results_iff ops B name p h args z).1 hr)

end

/-- In the WGSL of a checked program, no `+`, `-`, `*`, `/`, `sqrt` or `trunc` is a
const-expression; a call of two arguments reads variables, so it is not one either. -/
theorem toWgsl_noConstArith (name : String) (p : AProgram) (h : checked p = true) :
    (p.toWgsl name).noConstArith = true := by
  simp only [Evidentc.Assumed.Wgsl.FnDef.noConstArith, AProgram.toWgsl, Bool.and_eq_true,
    List.all_eq_true, List.mem_map]
  refine ⟨⟨Ir.stmtsToWgsl_noConstArith _ (checked_body h), ?_⟩,
    p.result.toWgsl_noConstArith (checked_result h)⟩
  rintro _ ⟨d, hd, rfl⟩
  cases d with
  | core n e => exact e.toWgsl_noConstArith (checked_core h n e hd)
  | call => rfl

/-- The checked lowering to Rust: refuses a name that is not `Target.validName`
(`Target.checkName`) and a program that is not `checked`. -/
def toRust? (name : String) (p : AProgram) : Except String Evidentc.Assumed.Rust.FnDef :=
  Evidentc.Target.checkName name <|
    if checked p then .ok (p.toRust name)
    else .error ("not checked: " ++ F32Program.uncheckedMessage ++
      ", or a call does not have as many arguments as its operation's arity, 1 or 2")

/-- The checked lowering to WGSL: refuses a name that is not `Target.validName`
(`Target.checkName`) and a program that is not `checked`. -/
def toWgsl? (name : String) (p : AProgram) : Except String Evidentc.Assumed.Wgsl.FnDef :=
  Evidentc.Target.checkName name <|
    if checked p then .ok (p.toWgsl name)
    else .error ("not checked: " ++ F32Program.uncheckedMessage ++
      ", or a call does not have as many arguments as its operation's arity, 1 or 2")

/-! ## Example and negative control -/

/-- `pow` alone, as an assumed call of two arguments. -/
def powNative : AProgram where
  params := [("x", .f32), ("y", .f32)]
  body := []
  decls := [.call "p" powOp ["x", "y"]]
  result := .var "p"

theorem powNative_checked : checked powNative = true := by decide

/-- The printed text of a checked lowering, or its error. -/
def printed {α : Type} (print : α → String) : Except String α → String
  | .ok f => print f
  | .error e => e

#guard printed rustPrint (toRust? "pow_native" powNative) ==
  "pub fn pow_native(x: f32, y: f32) -> f32 {\n    let p: f32 = x.powf(y);\n    p\n}"

#guard printed wgslPrint (toWgsl? "pow_native" powNative) ==
  "fn pow_native(x: f32, y: f32) -> f32 {\n    let p: f32 = pow(x, y);\n    return p;\n}"

/-- `powNative` with the given arguments of the call. -/
def powWith (op : AssumedOp) (args : List String) : AProgram :=
  { powNative with decls := [.call "p" op args] }

/-- **Negative control.** The check refuses a call of `pow` with one argument or with three, and
a call of the unary `exp` with two; the same program with `pow(x, y)` passes
(`powNative_checked`). -/
theorem refuses_wrong_arity :
    checked (powWith powOp ["x"]) = false ∧ checked (powWith powOp ["x", "y", "x"]) = false ∧
      checked (powWith expOp ["x", "y"]) = false := by
  decide

-- The refusals come from the arity rule: the library's check of each `shape` passes.
#guard (shape (powWith powOp ["x"])).checked && (shape (powWith powOp ["x", "y", "x"])).checked &&
  (shape (powWith expOp ["x", "y"])).checked
#guard (toRust? "pow_native" (powWith powOp ["x"])).toBool == false

/-- **Negative control.** Both lowerings refuse a name that injects text, the empty name, a
keyword, a reserved word and a name that is not snake case, with `Target.invalidNameMessage`,
on the checked `powNative`. -/
theorem refuses_invalid_names :
    ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
      (match toRust? n powNative with
        | .error m => m == Evidentc.Target.invalidNameMessage | .ok _ => false) &&
      (match toWgsl? n powNative with
        | .error m => m == Evidentc.Target.invalidNameMessage | .ok _ => false)) = true := by
  decide +kernel

end AssumedOps.Binary
