import Evidentc.Target.RustF32Indexed
import Evidentc.Target.WgslF32Indexed

/-!
# Rust and WGSL functions that return several `f32` values (H2)

Two new AST nodes beside `Rust.F32FnDef` and `Wgsl.F32FnDef`, with their semantics over every
binary32 interface and their printers: a Rust function that returns `[f32; N]` and a WGSL
function that returns `array<f32, N>`, `N` the number of results. Their statements, `let`
bindings and expressions are those of the existing `f32` functions, evaluated by the existing
semantics (`Rust.execLets`, `Wgsl.execLets`, `evalF32`); only the results are a list. The
array types are the library's `f32ArrayType` of the indexed form. No `vecN<f32>`, no
structure and no tuple.
-/

namespace Evidentc.Rust

open Evidentc.Template (fill)

/-- `pub fn name(p1: T1, ...) -> [f32; N] { body; lets; [r1, ..., rN] }`. -/
structure F32ArrayFnDef where
  name : String
  params : List (String × Ty)
  body : List Stmt
  lets : List (String × Expr)
  results : List Expr
  deriving Repr, DecidableEq

/-- The values `f(args)` returns, over `ops`: as `F32FnDef.evalF32`, with the results
evaluated in order. -/
def F32ArrayFnDef.evalF32 {F : Type} (ops : Binary32Ops F) (f : F32ArrayFnDef)
    (args : List (BitVec 32 ⊕ F)) : Option (List F) :=
  if (f.params.map (·.1)).Nodup then do
    let (env, fenv) ← bindParams f.params args
    let env ← execStmts env f.body
    let fenv ← execLets ops env f.lets fenv
    f.results.mapM (·.evalF32 ops env fenv)
  else none

def F32ArrayFnDef.print (f : F32ArrayFnDef) : String :=
  let params := f.params.map fun (p, t) =>
    fill paramTemplate [("param_name", p), ("param_type", t.token)]
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)] ++ "\n"
  let lets := f.lets.map fun (n, e) =>
    fill letF32Template [("name", n), ("type", Ty.f32.token), ("init", e.print)]
  fill u32FnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("return_type", f32ArrayType f.results.length),
    ("body", bodyText f.body ++ String.join (lets.map line)),
    ("result", arrayPrint f.results)]

#guard (F32ArrayFnDef.mk "f" [("x", .f32)] [] [("y", .sqrt (.var "x"))]
  [.var "y", .bin .mul (.paren (.var "y")) (.paren (.var "x"))]).print =
  "pub fn f(x: f32) -> [f32; 2] {\n    let y: f32 = x.sqrt();\n    [y, (y) * (x)]\n}"

end Evidentc.Rust

namespace Evidentc.Wgsl

open Evidentc.Template (fill)

/-- `fn name(p1: T1, ...) -> array<f32, N> { body; lets; return array<f32, N>(r1, ..., rN); }`. -/
structure F32ArrayFnDef where
  name : String
  params : List (String × Ty)
  body : List Stmt
  lets : List (String × Expr)
  results : List Expr
  deriving Repr, DecidableEq

/-- The values `f(args)` returns, over `ops`: as `F32FnDef.evalF32`, with the results
evaluated in order; `none` also when there is no result (WGSL has no array of length 0). -/
def F32ArrayFnDef.evalF32 {F : Type} (ops : Binary32Ops F) (f : F32ArrayFnDef)
    (args : List (BitVec 32 ⊕ F)) : Option (List F) :=
  if (f.params.map (·.1)).Nodup ∧ f.results ≠ [] then do
    let (env, fenv) ← bindParams f.params args
    let env ← execStmts env f.body
    let fenv ← execLets ops env f.lets fenv
    f.results.mapM (·.evalF32 ops env fenv)
  else none

/-- No `+`, `-`, `*` or `/` in the function is a const-expression (`Expr.noConstArith`). -/
def F32ArrayFnDef.noConstArith (f : F32ArrayFnDef) : Bool :=
  stmtsNoConstArith f.body && f.lets.all (·.2.noConstArith) && f.results.all (·.noConstArith)

def F32ArrayFnDef.print (f : F32ArrayFnDef) : String :=
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)]
  let params := f.params.map fun (p, t) =>
    fill paramTemplate [("param_name", p), ("param_type", t.token)]
  let lets := f.lets.map fun (n, e) =>
    fill letTemplate [("name", n), ("type", Ty.f32.token), ("init", e.print)]
  let array := fill arrayTemplate [("array_type", f32ArrayType f.results.length),
    ("elems", elemSeparator.intercalate (f.results.map (·.print)))]
  fill u32FnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("return_type", f32ArrayType f.results.length),
    ("body", bodyText f.body ++ String.join (lets.map fun l => line l ++ "\n")),
    ("return", line (fill returnTemplate [("expr", array)]))]

#guard (F32ArrayFnDef.mk "f" [("x", .f32)] [] [("y", .sqrt (.var "x"))]
  [.var "y", .bin .mul (.paren (.var "y")) (.paren (.var "x"))]).print =
  "fn f(x: f32) -> array<f32, 2> {\n    let y: f32 = sqrt(x);\n" ++
  "    return array<f32, 2>(y, (y) * (x));\n}"

end Evidentc.Wgsl
