import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Mutated lowerings, the negative controls

Each `Mutant` is a lowering of the evidentc library's `f32` expressions that differs from
`Evidentc.Ir.FExpr.toRust` and `Evidentc.Ir.FExpr.toWgsl` at the choices that have the shape of
`FExpr.min` (`selectLt p q p q`) or of `FExpr.max` (`selectLt p q q p`), and lowers every other
node by the library's lowering. It descends only through choices: a choice inside another
operation is lowered by the library, unmutated, which is enough for `PosterizeF32.program`, whose
choices are the initializers of its declarations.

* `minSwap` lowers `min a b` as `min b a` (the operands of `min` exchanged);
* `maxSwap` lowers `max a b` as `max b a`;
* `builtin` lowers `min a b` and `max a b` to the targets' built-ins, `f32::min(a, b)` and
  `f32::max(a, b)` in Rust and `min(a, b)` and `max(a, b)` in WGSL, whose results differ from
  the model's on a NaN (Rust returns the operand that is not a NaN) or are left to the
  implementation (WGSL, § 15.7.2). The library's ASTs have no such call, so this lowering puts
  the call's text in a name node (`Rust.Expr.var`, `Wgsl.Expr.var`), which the printers print as
  it is and which the semantics reads as an unbound name, with no value.

They are not checked lowerings and no theorem is about them: check.sh shows that its checks
reject the code they print (compiled and run for Rust; for WGSL, evaluated in the WGSL AST's
semantics of the library's WGSL AST and searched for a built-in call, since nothing here runs
WGSL).

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc Evidentc.Ir

inductive Mutant where
  | minSwap | maxSwap | builtin
  deriving Repr, DecidableEq

def Mutant.name : Mutant → String
  | .minSwap => "min_swap" | .maxSwap => "max_swap" | .builtin => "builtin_min_max"

def Mutant.all : List Mutant := [.minSwap, .maxSwap, .builtin]

def Mutant.ofName? (s : String) : Option Mutant := Mutant.all.find? (·.name == s)

/-- The mutated Rust lowering. -/
def toRustMutant (m : Mutant) : FExpr → Rust.Expr
  | .selectLt a b t f =>
    let a' := toRustMutant m a
    let b' := toRustMutant m b
    let t' := toRustMutant m t
    let f' := toRustMutant m f
    let isMin := a == t && b == f
    let isMax := a == f && b == t
    match m with
    | .minSwap => if isMin then .ifElse .lt (.paren b') (.paren a') b' a'
      else .ifElse .lt (.paren a') (.paren b') t' f'
    | .maxSwap => if isMax then .ifElse .lt (.paren b') (.paren a') a' b'
      else .ifElse .lt (.paren a') (.paren b') t' f'
    | .builtin =>
      if isMin then .var s!"f32::min({b'.print}, {a'.print})"
      else if isMax then .var s!"f32::max({a'.print}, {b'.print})"
      else .ifElse .lt (.paren a') (.paren b') t' f'
  | e => e.toRust

/-- The mutated WGSL lowering. -/
def toWgslMutant (m : Mutant) : FExpr → Wgsl.Expr
  | .selectLt a b t f =>
    let a' := toWgslMutant m a
    let b' := toWgslMutant m b
    let t' := toWgslMutant m t
    let f' := toWgslMutant m f
    let isMin := a == t && b == f
    let isMax := a == f && b == t
    match m with
    | .minSwap => if isMin then .select .lt (.paren b') (.paren a') b' a'
      else .select .lt (.paren a') (.paren b') t' f'
    | .maxSwap => if isMax then .select .lt (.paren b') (.paren a') a' b'
      else .select .lt (.paren a') (.paren b') t' f'
    | .builtin =>
      if isMin then .var s!"min({b'.print}, {a'.print})"
      else if isMax then .var s!"max({a'.print}, {b'.print})"
      else .select .lt (.paren a') (.paren b') t' f'
  | e => e.toWgsl

/-- The mutated Rust function of a program without `u32` statements: `let n: f32 = e;` for each
declaration, then the result, as `Evidentc.Ir.F32Program.toRust` prints it. -/
def F32Program.toRustMutant (m : Mutant) (name : String) (p : F32Program) : Rust.F32FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toRust)
  body := []
  lets := p.decls.map fun (n, e) => (n, PosterizeF32.toRustMutant m e)
  result := PosterizeF32.toRustMutant m p.result

/-- The mutated WGSL function of a program without `u32` statements. -/
def F32Program.toWgslMutant (m : Mutant) (name : String) (p : F32Program) : Wgsl.F32FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toWgsl)
  body := []
  lets := p.decls.map fun (n, e) => (n, PosterizeF32.toWgslMutant m e)
  result := PosterizeF32.toWgslMutant m p.result

private def x : FExpr := .var "x"
private def zero : FExpr := .lit 0 0
#guard (toRustMutant .minSwap (FExpr.min x zero)).print = "if (x) < (0.) { x } else { 0. }"
#guard (toRustMutant .maxSwap (FExpr.max x zero)).print = "if (0.) < (x) { x } else { 0. }"
#guard toRustMutant .maxSwap (FExpr.min x zero) = (FExpr.min x zero).toRust
#guard toRustMutant .minSwap (FExpr.max x zero) = (FExpr.max x zero).toRust
#guard (toRustMutant .builtin (FExpr.min x zero)).print = "f32::min(x, 0.)"
#guard (toWgslMutant .builtin (FExpr.max x zero)).print = "max(x, 0.)"
#guard (toWgslMutant .minSwap (FExpr.min x zero)).print = "select(0., x, (x) < (0.))"

end PosterizeF32
