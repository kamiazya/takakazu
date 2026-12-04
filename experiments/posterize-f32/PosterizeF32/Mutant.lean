import PosterizeF32.SelectRust
import PosterizeF32.SelectWgsl

/-!
# Mutated lowerings, the negative controls

Each `Mutant` is a lowering of the sibling IR that differs from `SExpr.toRust` and `SExpr.toWgsl`
at the choices that have the shape of `SExpr.min` (`selectLt p q p q`) or of `SExpr.max`
(`selectLt p q q p`), and lowers every other node as they do:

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
semantics of `WgslSel` and searched for a built-in call, since nothing here runs WGSL).

This module depends on Lean core and evidentc only.
-/

namespace PosterizeF32

open Evidentc

inductive Mutant where
  | minSwap | maxSwap | builtin
  deriving Repr, DecidableEq

def Mutant.name : Mutant → String
  | .minSwap => "min_swap" | .maxSwap => "max_swap" | .builtin => "builtin_min_max"

def Mutant.all : List Mutant := [.minSwap, .maxSwap, .builtin]

def Mutant.ofName? (s : String) : Option Mutant := Mutant.all.find? (·.name == s)

/-- The mutated Rust lowering. -/
def SExpr.toRustMutant (m : Mutant) : SExpr → Rust.Expr
  | .leaf e => e.toRust
  | .selectLt a b t f =>
    let a' := a.toRustMutant m
    let b' := b.toRustMutant m
    let t' := t.toRustMutant m
    let f' := f.toRustMutant m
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

/-- The mutated WGSL lowering. -/
def SExpr.toWgslMutant (m : Mutant) : SExpr → Wgsl.Expr
  | .leaf e => e.toWgsl
  | .selectLt a b t f =>
    let a' := a.toWgslMutant m
    let b' := b.toWgslMutant m
    let t' := t.toWgslMutant m
    let f' := f.toWgslMutant m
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

def SProgram.toRustMutant (m : Mutant) (name : String) (p : SProgram) : Rust.F32FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toRust)
  body := []
  lets := p.decls.map fun (n, e) => (n, e.toRustMutant m)
  result := p.result.toRustMutant m

def SProgram.toWgslMutant (m : Mutant) (name : String) (p : SProgram) : Wgsl.F32FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toWgsl)
  body := []
  lets := p.decls.map fun (n, e) => (n, e.toWgslMutant m)
  result := p.result.toWgslMutant m

private def x : SExpr := .leaf (.var "x")
private def zero : SExpr := .leaf (.lit 0 0)
#guard ((SExpr.min x zero).toRustMutant .minSwap).print = "if (x) < (0.) { x } else { 0. }"
#guard ((SExpr.max x zero).toRustMutant .maxSwap).print = "if (0.) < (x) { x } else { 0. }"
#guard (SExpr.min x zero).toRustMutant .maxSwap = (SExpr.min x zero).toRust
#guard (SExpr.max x zero).toRustMutant .minSwap = (SExpr.max x zero).toRust
#guard ((SExpr.min x zero).toRustMutant .builtin).print = "f32::min(x, 0.)"
#guard ((SExpr.max x zero).toWgslMutant .builtin).print = "max(x, 0.)"
#guard ((SExpr.min x zero).toWgslMutant .minSwap).print = "select(0., x, (x) < (0.))"

end PosterizeF32
