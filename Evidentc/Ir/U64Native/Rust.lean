import Evidentc.Template

/-!
# A Rust AST for a small `u64` subset, its semantics and the printer

The target of the native printing (`Evidentc.Ir.U64Native`): a function with `u64` parameters that
returns an array of `u64` values,

```
pub fn NAME(p1: u64, p2: u64) -> [u64; N] {
    let a = e;
    [r1, ..., rN]
}
```

with immutable `let` bindings and expressions built from variables, integer literals with the
suffix `u64`, `^`, `>>` and `<<` by an integer literal with the suffix `u32`, and the method
calls `a.wrapping_add(b)` and `a.wrapping_mul(b)`. It is a sibling of the `u32` subset of
`Evidentc.Rust` (`Evidentc/Target/Rust.lean`), which it does not change.

## Semantics

`FnDef.eval` gives the values the function returns, as `Option (List (BitVec 64))`. What it
assumes about Rust (from the Rust reference and the documentation of the `u64` methods of the
standard library, not proven here):

* `a ^ b` on `u64` is the bitwise xor (Arithmetic and Logical Binary Operators);
* `a >> k` and `a << k` on `u64` with an integer literal `k` below `64` are the logical shifts
  of `BitVec 64` (`u64` implements `Shr<u32>` and `Shl<u32>`; `>>` on an unsigned type fills
  with zeros). A shift by `64` or more is not given a value: rustc rejects a constant shift
  amount of `64` or more on `u64` (the deny-by-default `arithmetic_overflow` lint);
* `a.wrapping_add(b)` and `a.wrapping_mul(b)` on `u64` are `a + b` and `a * b` modulo `2^64`
  (the `u64` methods of the standard library). Every literal is printed with the suffix
  `u64`, so a literal receiver has type `u64`;
* an integer literal with the suffix `u64` denotes its value; the AST holds a `BitVec 64`, so
  every literal is below `2^64`;
* `let x = e;` binds `x`, immutably, to the value of `e`; reading a variable reads the
  innermost binding with that name;
* the parameters are immutable bindings of the arguments; a function whose parameter names
  are not distinct (rustc rejects it), or a call with another number of arguments, is not
  given a value;
* an array expression `[e1, ..., eN]` evaluates its elements from left to right and has type
  `[u64; N]`; the return type is printed with `N` the number of elements.

## Printer

`FnDef.print` turns the AST into Rust source through the templates below, filled by
`Evidentc.Template.fill`. The printer is not proven to produce text that parses to the same
AST. `FnDef.printWith` prints with a fault (`Fault`), for the negative controls of a
consumer's checks: the carry of every addition dropped, or the two 32-bit words of every
literal exchanged.

This module depends on Lean core and `Evidentc.Template` only.
-/

namespace Evidentc.Ir.U64Native.Rust

open Evidentc.Template (fill)

/-- A `u64` expression. -/
inductive Expr where
  | var (name : String)
  | lit (v : BitVec 64)
  | xor (a b : Expr)
  /-- `a >> k`, with `k` an integer literal. -/
  | shr (a : Expr) (k : Nat)
  /-- `a << k`, with `k` an integer literal. -/
  | shl (a : Expr) (k : Nat)
  /-- `a.wrapping_add(b)`. -/
  | add (a b : Expr)
  /-- `a.wrapping_mul(b)`. -/
  | mul (a b : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- `pub fn name(p1: u64, ...) -> [u64; N] { let x = e; ...; [r1, ..., rN] }`. -/
structure FnDef where
  name : String
  params : List String
  lets : List (String × Expr)
  results : List Expr
  deriving Repr, DecidableEq, Inhabited

/-! ## Semantics -/

abbrev Env := List (String × BitVec 64)

def Env.lookup : Env → String → Option (BitVec 64)
  | [], _ => none
  | (m, v) :: rest, n => if m = n then some v else Env.lookup rest n

def Expr.eval (env : Env) : Expr → Option (BitVec 64)
  | .var n => env.lookup n
  | .lit v => some v
  | .xor a b => do pure ((← a.eval env) ^^^ (← b.eval env))
  | .shr a k => if k < 64 then do pure ((← a.eval env) >>> k) else none
  | .shl a k => if k < 64 then do pure ((← a.eval env) <<< k) else none
  | .add a b => do pure ((← a.eval env) + (← b.eval env))
  | .mul a b => do pure ((← a.eval env) * (← b.eval env))

/-- The `let` bindings, in order. -/
def execLets (env : Env) : List (String × Expr) → Option Env
  | [] => some env
  | (n, e) :: ls => do execLets ((n, ← e.eval env) :: env) ls

def FnDef.eval (f : FnDef) (args : List (BitVec 64)) : Option (List (BitVec 64)) :=
  if f.params.Nodup ∧ args.length = f.params.length then do
    let env ← execLets (f.params.zip args) f.lets
    f.results.mapM (·.eval env)
  else none

/-! ## Printer -/

def fnTemplate : String := "pub fn $fn_name($params) -> [u64; $len] {\n$body    [$results]\n}"
def paramTemplate : String := "$name: u64"
def letTemplate : String := "    let $name = $init;\n"
def litTemplate : String := "$digits$suffix"
def shiftTemplate : String := "$lhs $op $amount$suffix"
def binTemplate : String := "$lhs $op $rhs"
def methodTemplate : String := "$receiver.$method($arg)"
def parenTemplate : String := "($expr)"
/-- The addition of the fault `noCarry`: the two halves added apart, the carry dropped. -/
def noCarryTemplate : String :=
  "(((($lhs >> 32u32) as u32).wrapping_add((($rhs) >> 32u32) as u32) as u64) << 32u32) | " ++
    "((($lhs) as u32).wrapping_add(($rhs) as u32) as u64)"

/-- A fault of the printer, for the negative controls. -/
inductive Fault where
  | none
  /-- Every `wrapping_add` printed as two `u32` additions of the halves, without the carry. -/
  | noCarry
  /-- Every literal printed with its upper and lower 32-bit words exchanged. -/
  | swapWords
  deriving Repr, DecidableEq

/-- An operand of an operator, or a receiver, printed as `s`: parenthesized when it is an
operator. -/
def operand (e : Expr) (s : String) : String :=
  match e with
  | .xor .. | .shr .. | .shl .. => fill parenTemplate [("expr", s)]
  | _ => s

def Expr.printWith (fault : Fault) : Expr → String
  | .var n => n
  | .lit v =>
    let v := if fault = .swapWords then v.rotateLeft 32 else v
    fill litTemplate [("digits", toString v.toNat), ("suffix", "u64")]
  | .xor a b => fill binTemplate [("lhs", operand a (a.printWith fault)), ("op", "^"),
      ("rhs", operand b (b.printWith fault))]
  | .shr a k => fill shiftTemplate [("lhs", operand a (a.printWith fault)), ("op", ">>"),
      ("amount", toString k), ("suffix", "u32")]
  | .shl a k => fill shiftTemplate [("lhs", operand a (a.printWith fault)), ("op", "<<"),
      ("amount", toString k), ("suffix", "u32")]
  | .add a b =>
    if fault = .noCarry then
      fill parenTemplate [("expr", fill noCarryTemplate [("lhs", operand a (a.printWith fault)),
        ("rhs", b.printWith fault)])]
    else fill methodTemplate [("receiver", operand a (a.printWith fault)),
      ("method", "wrapping_add"), ("arg", b.printWith fault)]
  | .mul a b => fill methodTemplate [("receiver", operand a (a.printWith fault)),
      ("method", "wrapping_mul"), ("arg", b.printWith fault)]

def FnDef.printWith (fault : Fault) (f : FnDef) : String :=
  fill fnTemplate [("fn_name", f.name),
    ("params", ", ".intercalate (f.params.map fun p => fill paramTemplate [("name", p)])),
    ("len", toString f.results.length),
    ("body", String.join (f.lets.map fun (n, e) =>
      fill letTemplate [("name", n), ("init", e.printWith fault)])),
    ("results", ", ".intercalate (f.results.map (·.printWith fault)))]

def FnDef.print (f : FnDef) : String := f.printWith .none

#guard (FnDef.mk "f" ["z"] [("a", .xor (.var "z") (.shr (.var "z") 30))]
    [.mul (.var "a") (.lit 5)]).print ==
  "pub fn f(z: u64) -> [u64; 1] {\n    let a = z ^ (z >> 30u32);\n    [a.wrapping_mul(5u64)]\n}"

end Evidentc.Ir.U64Native.Rust
