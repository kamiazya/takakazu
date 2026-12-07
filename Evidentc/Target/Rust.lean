import Evidentc.Template
import Evidentc.Target.Binary32
import Evidentc.Target.Loop

/-!
# A Rust AST for small `u32` and `f32` subsets, their semantics and the printer

A typed target for generators that emit Rust. The AST covers two small subsets of Rust.
The `u32` subset: a function with one `u32` parameter and a `u32` result (`FnDef`), or
with any number of `u32` parameters and a `u32` result (`U32FnDef`), `let mut` and `let`
bindings,
assignments `x = e` and compound assignments such as `x ^= e`, the binary operators `^`, `&`,
`|`, `<<`, `>>`, `/` and `%`, the method calls `a.wrapping_add(b)`, `a.wrapping_sub(b)`,
`a.wrapping_mul(b)` and `a.rotate_left(b)`, the `if` expression `if a == b { t } else { f }` and
`if a < b { t } else { f }`, variables and integer literals, the loop
`for i in 0..Nu32 { ... }` with a literal count `N` and no `break`, and a tail expression.
The `f32` subset: a function with
`u32` and `f32` parameters and an `f32` result (`F32FnDef`), whose body is `u32` statements as
above followed by immutable `f32` bindings `let x: f32 = e;`, and whose tail expression and
binding initializers are built from the binary operators `+`, `-`, `*` and `/`, the `f32`
parameters and bindings, decimal literals such as `1000.0`, the conversion `e as f32` of a
`u32` expression, the square root `e.sqrt()`, the integer part `e.trunc()`, the floor `e.floor()`, the value
`f32::from_bits(w)` of a word `w`, which is `x as u32` (an `f32` variable converted to `u32`)
shifted left by literals, the biased exponent field `((x.to_bits() >> 23u32) & 255u32) as f32` of an
`f32` variable `x`, `if a < b { t } else { f }` on `f32` operands, and parentheses. Functions with several `u32` result words: a function
with `u32` parameters that returns an array (`ArrayFnDef`,
`pub fn f(p: u32, ...) -> [u32; N] { ...; [e1, ..., eN] }`), and a function that updates an
array in place through a mutable reference (`InPlaceFnDef`,
`pub fn f(state: &mut [u32; N]) { let p = state[0]; ...; *state = [e1, ..., eN]; }`), both
with `u32` statements as above. It grows only when a generator needs more.
Lowerings from a model to this AST, and the proofs that they preserve the model's
meaning, belong to the generator that defines the model.

## Semantics of the `u32` subset

`FnDef.eval` and `U32FnDef.eval` give the value the function returns, as
`Option (BitVec 32)`; `none` means the program is rejected or has no defined result. Every value has Rust type `u32`.
The `f32` constructs (`+`, `-` and `*` as binary operators, decimal literals,
`e as f32`, `e.sqrt()`, `e.trunc()`, `e.floor()`, `f32::from_bits(e)`, `e as u32` and the exponent field) are
not given a `u32` value; `(e)` denotes `e`. What the semantics assumes about Rust (from the Rust reference and the
documentation of the standard library, not proven here):

* `a ^ b`, `a & b` and `a | b` on `u32` are bitwise xor, and and or (Arithmetic and Logical
  Binary Operators);
* `a % b` on `u32` is the remainder of unsigned division when `b` is not `0`. When `b` is
  `0`, Rust panics ("attempt to calculate the remainder with a divisor of zero"), whatever
  the overflow checks, and rustc rejects a constant divisor of `0` (the deny-by-default
  `unconditional_panic` lint); the semantics gives it no value (Arithmetic and Logical
  Binary Operators, and the documentation of `u32`);
* `a / b` on `u32` is the quotient of unsigned division, rounded toward zero, when `b` is not
  `0`; by `0` Rust panics ("attempt to divide by zero") and rustc rejects a constant divisor of
  `0` (`unconditional_panic`); the semantics gives it no value. Unsigned division cannot
  overflow;
* `a == b` and `a < b` on `u32` are equality and the unsigned order (Comparison Operators),
  and `if c { t } else { f }`, with `c` such a comparison, is `t` when `c` is true and `f`
  otherwise (If expressions). Rust evaluates only one of `t` and `f`; the semantics
  evaluates both and gives no value when either has none. For the expressions of this subset
  that is stricter than Rust, never more permissive: an operand that has no value in the
  semantics is rejected by rustc (an unbound name, a literal of `2^32` or more, a constant
  shift of 32 or more, a method call on a receiver of unknown type) or panics (a `%` or `/` by a run-time zero; a shift by a run-time
  amount of 32 or more panics with overflow checks on and is masked with them off), and Rust need not evaluate it. The type of the `if` expression
  is the type of `t` and `f`, so `Expr.hasVar` counts the variables of `t` and `f`, not of
  the comparison: an `if` of two literals has the type of an unsuffixed literal and is not
  given a value as the receiver of a method call;
* `a << b` and `a >> b` on `u32` with `b < 32` are the logical shifts of `BitVec 32`
  (bits shifted out are discarded, `>>` on an unsigned type fills with zeros);
* `a.wrapping_add(b)`, `a.wrapping_sub(b)` and `a.wrapping_mul(b)` on `u32` are `a + b`,
  `a - b` and `a * b` modulo `2^32`, and `a.rotate_left(b)` with `b < 32` is `a` rotated left by `b` bits (the
  `u32` methods of the Rust standard library; `rotate_left` takes its amount as a `u32`).
  A rotation by 32 or more is not given a value, although Rust defines it; this is
  stricter than Rust, never more permissive;
* a method call is given a value only when its receiver reads a variable (`Expr.hasVar`,
  which also counts a variable in a shift amount). The receiver of a method call must have a
  known type, and an integer literal without a suffix, or an expression of such literals,
  has none: rustc rejects `5.wrapping_add(x)` and `(1 ^ 2).wrapping_add(x)` (error E0689).
  The printer writes every integer literal with the suffix `u32` (see below), so the rule is
  stricter than Rust for the printed code, never more permissive;
* a shift by 32 or more is not given a value: a constant shift amount of 32 or more on
  `u32` is rejected by rustc (the deny-by-default `arithmetic_overflow` lint), and a
  run-time one panics with overflow checks on and masks the amount with them off. The
  semantics returns `none` for it, so a theorem that concludes `some` also shows that
  no such shift is evaluated;
* an integer literal denotes its value; a literal of `2^32` or more is not given a value.
  The printer writes every integer literal of an expression with the suffix `u32` (`7u32`,
  also as a shift amount and as the argument of `rotate_left`), so that its type is `u32`
  whatever rustc infers from the context. Without the suffix, a literal whose type nothing
  else fixes is inferred as `i32`: `let t = 4294967295;`, read only by comparisons with other
  literals, is then rejected as out of range (the deny-by-default `overflowing_literals`
  lint), and `t.wrapping_add(x)` after `let t = 5;` is rejected (error E0689);
* reading a variable reads the innermost binding with that name; an assignment and a
  compound assignment need a mutable binding. `let mut x = e;` binds `x` mutably and
  `let x = e;` immutably, to the value of `e` (Let statements, Identifier patterns); an
  assignment to an immutable binding is rejected by rustc (E0384);
* the parameters of a function are immutable bindings of the arguments. A function whose
  parameter names are not distinct (rustc rejects it), or a call with a number of
  arguments other than the number of parameters, is not given a value;
* `for i in 0..Nu32 { body }`, with `N` an integer literal below `2^32`, runs the block
  `body` `N` times, the `k`-th time (from `0`) with `i` bound, immutably, to `k`, each time on
  the variables as the previous time left them (Loops and other breakable expressions,
  Iterator loops: the pattern `i` is bound to each value the iterator yields; the iterator of
  the range expression `0..Nu32`, of type `std::ops::Range<u32>`, yields `0`, `1`, ...,
  `N - 1` in this order, Range expressions and the documentation of `Range`). The body is a
  block expression, so the `let` bindings it makes are local to one run (Block expressions,
  and the scopes of the Rust reference: a binding's scope ends with its block), while an
  assignment to a variable declared before the loop changes that variable. The body here has
  no `break`, `continue` or `return`, so the loop runs exactly `N` times and its value is
  `()`. The semantics runs the iterations with `Evidentc.forRange`, which recurses on `N`,
  and drops the bindings of each run with `Evidentc.dropScope`. A count of `2^32` or more is
  not given a value: the literal `Nu32` would be out of range for `u32`, which rustc rejects
  (the deny-by-default `overflowing_literals` lint). An assignment to `i` in the body has no
  value (the binding is immutable; rustc rejects it, E0384).

## Semantics of the functions with several result words

`ArrayFnDef.eval` gives the words the function returns, as `Option (List (BitVec 32))`, and
`InPlaceFnDef.run` gives the words that the function leaves in the array it is called with.
Statements and expressions are evaluated as in the `u32` subset. What the semantics assumes
about Rust (from the Rust reference, not proven here):

* an array expression `[e1, ..., eN]` evaluates its elements from left to right and is an
  array of type `[u32; N]` (Array expressions). The return type `[u32; N]` is printed with
  `N` the number of elements, so the types agree;
* in `InPlaceFnDef`, the parameter `state: &mut [u32; N]` refers to the caller's array of
  `N` words. `state[i]`, with `i` an integer literal below `N`, reads word `i` of that array
  (Array and slice indexing expressions; the index auto-dereferences the reference, and
  `u32` is `Copy`); the function prints one immutable binding `let x = state[i];` for each
  word, in order. `*state = [e1, ..., eN];` evaluates the array expression and then
  overwrites the whole array, so the caller's array holds `e1`, ..., `eN` when the function
  returns. Nothing else in the function reads or writes the array;
* the in-place function is given a value only when the array has as many words as there are
  bindings and stored elements, the bound names are distinct, and the name of the reference
  is neither a bound name nor declared in the body: such a binding or declaration would
  shadow the reference, and `*state` would then not be the array. An expression that reads
  the reference itself has no value (it is not bound in the environment).

## Semantics of the `f32` subset

`F32FnDef.evalF32 ops` gives the value the function returns, as `Option F`, where `F` and
`ops : Binary32Ops F` are a carrier of `f32` values and its operations
(`Evidentc.Binary32Ops`). The semantics holds for every instance; the intended one is
`Evidentc.Binary32.rne`, IEEE 754 binary32 with round-to-nearest-even. Arguments are
`.inl v` for a `u32` parameter and `.inr x` for an `f32` parameter; the `u32` parameters and
statements are evaluated as in the `u32` subset, and the `f32` parameters are kept apart,
in a list of (name, value). What the semantics assumes about Rust (not proven here):

* `a + b`, `a - b`, `a * b` and `a / b` on `f32` are `ops.add a b`, `ops.sub a b`,
  `ops.mul a b` and `ops.div a b`, `e as f32` on a `u32` value is `ops.ofU32 e`, and
  `e.sqrt()` is `ops.sqrt e`: functions of their operands. With `ops = Binary32.rne` this is IEEE 754 binary32 with
  round-to-nearest-even, which is what the Rust reference documents for `f32` arithmetic
  and for `as` casts from integers, and what the standard library documents for `f32::sqrt`
  (its section Precision, in the documentation of Rust 1.97.1: the result is the
  infinite-precision result rounded, as IEEE 754 squareRoot, and this is guaranteed not to
  change). That a given compiler and machine behave like this is
  an assumption, recorded by the generator as a claim. It does not hold on targets whose
  `f32` arithmetic is not IEEE 754 (for example x87 without SSE2). rustc does not contract
  `a * b + c` into a fused multiply-add. The bits of a NaN result are not modelled: Rust
  does not fix them, and `Binary32.rne` returns one quiet NaN. A NaN result is assumed to be
  any NaN, with sign and payload unspecified; its bits need not be a function of the operands
  (rustc's code generation may exchange the operands of a commutative operation), so these
  operations are functions of their operands only up to the bits of NaN results
  (`Evidentc.Binary32`, section NaN results);
* `-e` on `f32` is `ops.neg e`, on every operand, a literal included (`-1.5`; Rust has no
  negative literal token, so this is unary minus applied to `1.5`, and rustc infers `f32` for it as
  for the literal). With `ops = Binary32.rne` it is `Binary32.neg`, the sign bit flipped, also of
  a zero and a NaN: IEEE 754 negate (§ 5.5.1), which rounds nothing. That rustc's `-` on `f32`
  flips the sign bit of a NaN too is assumed, as the bits of other NaN results are not;
* `e.sqrt()` is given a value only when `e` reads a variable: rustc rejects a method call on
  a float literal whose type is not yet inferred (error E0689);
* `e.trunc()` is `ops.trunc e`, given a value only when `e` reads a variable, as for
  `e.sqrt()`. The standard library of Rust 1.97.1 documents `f32::trunc` as the integer part
  of `e`, truncated toward zero, and states that it always returns the precise result, so it
  rounds nothing; with `ops = Binary32.rne` it is `Binary32.trunc`;
* `e.floor()` is `ops.floor e`, given a value only when `e` reads a variable, as for
  `e.trunc()`. The standard library of Rust 1.97.1 documents `f32::floor` as the largest integer
  less than or equal to `e`, and states that it always returns the precise result, so it rounds
  nothing; with `ops = Binary32.rne` it is `Binary32.floor`. Rust's `f32::fract` is `e - e.trunc()`,
  not `e - e.floor()`, and is not part of this subset;
* `f32::from_bits(w)` is `ops.ofBits v`, where `v` is the `u32` value of the word `w`: `x as u32`
  for an `f32` variable `x` is `ops.toU32 x`, and `a << b` of a word `a` and a `u32`
  expression `b` is evaluated as in the `u32` subset (`Expr.evalWord`). `x as u32` is given a
  value only for a variable `x` (stricter than Rust). With `ops = Binary32.rne`, `ops.toU32`
  and `ops.ofBits` have values only where Rust's own results are the ones of WGSL
  (`Binary32.toU32`, `Binary32.ofBits`): the reference of Rust 1.97.1 (Numeric cast) rounds
  a float cast to an integer toward zero, gives `0` for a NaN and saturates out of range, and
  the standard library documents `f32::from_bits` as a transmutation of the bits;
* `((x.to_bits() >> 23u32) & 255u32) as f32` for an `f32` variable `x` (one node, `Expr.exponentField`)
  is `ops.ofU32 v`, where `v` is `ops.exponentField x`, the biased exponent field of `x`. With
  `ops = Binary32.rne` it has a value only where `x` is finite (`Binary32.exponentField`), where it
  is the integer `E` from `0` to `254`, which the conversion keeps exactly: the standard library of
  Rust 1.97.1 documents `f32::to_bits` as a transmutation (`transmute::<f32, u32>`), `>>` on `u32`
  is the logical shift and `&` the bitwise and (Arithmetic and Logical Binary Operators), and `as
  f32` of a `u32` rounds to nearest (Numeric cast), which on the integers below `256` is exact in
  the model (`Binary32.ofU32_exact_of_lt`). For an infinity or
  a NaN Rust gives `255`, which the semantics does not give, since WGSL's value is indeterminate
  there. That `x` holds the model's value is assumed, as for every operation. The node's value
  is defined as the IR's, so `Ir.FExpr.toRust_evalF32` holds on it by definition; that the
  printed text computes that value is this assumption, not a theorem;
* `e as f32` is given a value only when `e` reads a variable: an integer literal without a
  suffix is inferred as `i32` there (the printed literals have the suffix `u32`, so the rule
  is stricter than Rust for the printed code);
* a decimal literal `m / 10 ^ e`, printed without a suffix (as in `1000.0`) and inferred
  to have type `f32`, denotes `ops.ofDecimal m e`. It is given a value only when
  `Binary32.literalOk m e` (stricter than rustc, which rejects a literal that rounds to
  infinity). The semantics does not check that the literal is inferred to be `f32` rather
  than `f64`; every operand of `f32` operators is `f32` in this subset, so rustc infers `f32`;
* `(e)` denotes `e`, and reading an `f32` variable reads the innermost `f32` binding with
  that name;
* `let x: f32 = e;` evaluates `e` once and binds `x`, immutably, to its value; the later
  bindings and the tail expression read that value. The bindings come after the `u32`
  statements, so their initializers read the `u32` variables as the statements leave them.
  The semantics keeps `u32` and `f32` variables apart; in Rust they share one scope, so a
  binding with the name of a `u32` variable would shadow it, which the semantics does not
  model (lowerings avoid it);
* `if a < b { t } else { f }` with `f32` operands is `t` if `ops.lt a b` and `f` otherwise.
  With `ops = Binary32.rne` this is IEEE 754 compareQuietLess (`Binary32.lt`): the standard
  library of Rust 1.97.1 documents `PartialOrd for f32` as the IEEE 754 partial order, so `<` is
  false when an operand is a NaN, and `-0.0 < 0.0` is false. The comparison is given a value only
  when one of its operands reads a variable, so that the literals it compares are inferred to
  be `f32` rather than defaulting to `f64`. Rust evaluates one of the two values; the semantics
  evaluates both, and gives no value when one has none, which is stricter than Rust, never more
  permissive. The value of the `if` has the type of `f32` operands, so a comparison inside an
  `f32` expression compares `f32` values (`==` is not given an `f32` value);
* the `u32` constructs (`^`, `<<`, `>>`, `%`, the method calls and integer literals) are not
  given an `f32` value.

Types are not checked beyond this: the semantics does not model a Rust type checker.
Whether printed text parses and type-checks is not proven here; a generator that uses
this AST checks it by running rustc on its output.

## Printer

`FnDef.print`, `U32FnDef.print`, `F32FnDef.print`, `ArrayFnDef.print` and `InPlaceFnDef.print` turn the AST into Rust source through the templates below, filled by
`Evidentc.Template.fill`. The printer is not proven to produce text that parses to the
same AST.

This module depends on Lean core only.
-/

namespace Evidentc.Rust

open Evidentc.Template (fill)

inductive Ty where
  | u32
  | f32
  deriving Repr, DecidableEq

inductive BinOp where
  | xor
  /-- `&`, bitwise and on `u32`. -/
  | and
  /-- `|`, bitwise or on `u32`. -/
  | or
  | shl
  | shr
  /-- `+`, given a value on `f32` only. -/
  | add
  /-- `-`, given a value on `f32` only. -/
  | sub
  /-- `*`, given a value on `f32` only. -/
  | mul
  /-- `/`, on `u32` (by a non-zero divisor; `/` by zero panics) and on `f32`. -/
  | div
  /-- `%`, given a value on `u32` only. -/
  | rem
  deriving Repr, DecidableEq

/-- A comparison operator. -/
inductive CmpOp where
  /-- `==` -/
  | eq
  /-- `<` -/
  | lt
  deriving Repr, DecidableEq

/-- A method of `u32` with one argument. -/
inductive Method where
  /-- `wrapping_add` -/
  | wrappingAdd
  /-- `wrapping_sub` -/
  | wrappingSub
  /-- `wrapping_mul` -/
  | wrappingMul
  /-- `rotate_left` -/
  | rotateLeft
  deriving Repr, DecidableEq

inductive Expr where
  | var (name : String)
  | lit (n : Nat)
  /-- An `f32` decimal literal: digits `m` with `e` digits after the decimal point, which
  denotes `m / 10 ^ e`. Printed without a suffix, as in `1000.0` (`m = 10000`, `e = 1`);
  with `e = 0` it is printed with a trailing point, as in `5.`. -/
  | f32Lit (m e : Nat)
  /-- `(e)`. -/
  | paren (e : Expr)
  | bin (op : BinOp) (lhs rhs : Expr)
  /-- `-e`, the negation of an `f32` value. -/
  | neg (e : Expr)
  /-- `receiver.method(arg)` -/
  | method (m : Method) (receiver arg : Expr)
  /-- `e as f32`, the conversion of a `u32` value. -/
  | asF32 (e : Expr)
  /-- `e.sqrt()`, the method `f32::sqrt`. -/
  | sqrt (e : Expr)
  /-- `e.trunc()`, the method `f32::trunc`. -/
  | trunc (e : Expr)
  /-- `e.floor()`, the method `f32::floor`. -/
  | floor (e : Expr)
  /-- `e as u32`, the conversion of an `f32` value. -/
  | asU32 (e : Expr)
  /-- `f32::from_bits(e)`, the `f32` value with the bits of the `u32` value `e`. -/
  | fromBits (e : Expr)
  /-- `((x.to_bits() >> 23u32) & 255u32) as f32`: the biased exponent field of the `f32` variable
  `x`, converted to `f32`. -/
  | exponentField (x : String)
  /-- `if a op b { t } else { f }` -/
  | ifElse (op : CmpOp) (a b t f : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  /-- `let mut name = init;` -/
  | letMut (name : String) (init : Expr)
  /-- `let name = init;`, an immutable binding. -/
  | letImm (name : String) (init : Expr)
  /-- `name op= rhs;` -/
  | opAssign (op : BinOp) (name : String) (rhs : Expr)
  /-- `name = rhs;` -/
  | assign (name : String) (rhs : Expr)
  /-- `for var in 0..countu32 { body }` -/
  | forRange (var : String) (count : Nat) (body : List Stmt)
  deriving Repr

/- `deriving DecidableEq` does not handle the nested occurrence `List Stmt` in Lean v4.19.0,
so the instance is written out, by structural recursion. -/
mutual
/-- Decidable equality of statements. -/
def Stmt.decEq : (a b : Stmt) → Decidable (a = b)
  | .letMut n e, .letMut n' e' =>
    if h : n = n' ∧ e = e' then isTrue (by rw [h.1, h.2])
    else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
  | .letImm n e, .letImm n' e' =>
    if h : n = n' ∧ e = e' then isTrue (by rw [h.1, h.2])
    else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
  | .opAssign o n e, .opAssign o' n' e' =>
    if h : o = o' ∧ n = n' ∧ e = e' then isTrue (by rw [h.1, h.2.1, h.2.2])
    else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl, rfl⟩)
  | .assign n e, .assign n' e' =>
    if h : n = n' ∧ e = e' then isTrue (by rw [h.1, h.2])
    else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
  | .forRange i n b, .forRange i' n' b' =>
    match Stmt.decEqList b b' with
    | isTrue hb =>
      if h : i = i' ∧ n = n' then isTrue (by rw [h.1, h.2, hb])
      else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
    | isFalse hb => isFalse (by intro h'; cases h'; exact hb rfl)
  | .letMut .., .letImm .. | .letMut .., .opAssign .. | .letMut .., .assign ..
  | .letMut .., .forRange .. | .letImm .., .letMut .. | .letImm .., .opAssign ..
  | .letImm .., .assign .. | .letImm .., .forRange .. | .opAssign .., .letMut ..
  | .opAssign .., .letImm .. | .opAssign .., .assign .. | .opAssign .., .forRange ..
  | .assign .., .letMut .. | .assign .., .letImm .. | .assign .., .opAssign ..
  | .assign .., .forRange .. | .forRange .., .letMut .. | .forRange .., .letImm ..
  | .forRange .., .opAssign .. | .forRange .., .assign .. =>
    isFalse (by intro h; cases h)
/-- Decidable equality of lists of statements. -/
def Stmt.decEqList : (a b : List Stmt) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
  | s :: ss, t :: ts =>
    match Stmt.decEq s t, Stmt.decEqList ss ts with
    | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
    | isFalse h₁, _ => isFalse (by intro h; cases h; exact h₁ rfl)
    | _, isFalse h₂ => isFalse (by intro h; cases h; exact h₂ rfl)
end

instance : DecidableEq Stmt := Stmt.decEq

/-- `pub fn name(param: paramTy) -> retTy { body; result }`; the body may be empty. -/
structure FnDef where
  name : String
  param : String
  paramTy : Ty
  retTy : Ty
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

/-- `pub fn name(p1: u32, p2: u32, ...) -> u32 { body; result }`: every parameter and the
result have type `u32`; the body may be empty. -/
structure U32FnDef where
  name : String
  params : List String
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

/-- `pub fn name(p1: T1, p2: T2, ...) -> f32 { body; lets; result }`: parameters of type
`u32` or `f32`, `u32` statements, `f32` bindings `let x: f32 = e;` (`lets`, as pairs
`(x, e)`), and an `f32` result; the body and the bindings may be empty. -/
structure F32FnDef where
  name : String
  params : List (String × Ty)
  body : List Stmt
  lets : List (String × Expr)
  result : Expr
  deriving Repr, DecidableEq

/-- `pub fn name(p1: u32, p2: u32, ...) -> [u32; N] { body; [r1, ..., rN] }`, with `N` the
number of results: every parameter has type `u32`, and the result is an array of the
values of the result expressions; the body may be empty. -/
structure ArrayFnDef where
  name : String
  params : List String
  body : List Stmt
  results : List Expr
  deriving Repr, DecidableEq

/-- `pub fn name(state: &mut [u32; N]) { let l1 = state[0]; ...; let lN = state[N - 1]; body;
*state = [r1, ..., rN]; }`, with `N` the number of results: the words of the array are
bound, immutably, to the names `loads`, in order, and the results are stored back into the
array; the body may be empty. -/
structure InPlaceFnDef where
  name : String
  state : String
  loads : List String
  body : List Stmt
  results : List Expr
  deriving Repr, DecidableEq

/-! ## Semantics of the `u32` subset -/

/-- A binding: name, whether it is mutable, and its value. The head is innermost. -/
abbrev Env := List (String × Bool × BitVec 32)

def Env.lookup : Env → String → Option (Bool × BitVec 32)
  | [], _ => none
  | (m, mu, v) :: rest, n => if m = n then some (mu, v) else Env.lookup rest n

/-- Overwrite the innermost binding of `n`. -/
def Env.set : Env → String → BitVec 32 → Env
  | [], _, _ => []
  | (m, mu, v) :: rest, n, w => if m = n then (m, mu, w) :: rest else (m, mu, v) :: Env.set rest n w

def BinOp.apply : BinOp → BitVec 32 → BitVec 32 → Option (BitVec 32)
  | .xor, a, b => some (a ^^^ b)
  | .and, a, b => some (a &&& b)
  | .or, a, b => some (a ||| b)
  | .shl, a, b => if b.toNat < 32 then some (a <<< b.toNat) else none
  | .shr, a, b => if b.toNat < 32 then some (a >>> b.toNat) else none
  | .rem, a, b => if b = 0 then none else some (a % b)
  | .div, a, b => if b = 0 then none else some (a / b)
  | .add, _, _ | .sub, _, _ | .mul, _, _ => none

def CmpOp.apply : CmpOp → BitVec 32 → BitVec 32 → Bool
  | .eq, a, b => a == b
  | .lt, a, b => a.ult b

def Method.apply : Method → BitVec 32 → BitVec 32 → Option (BitVec 32)
  | .wrappingAdd, a, b => some (a + b)
  | .wrappingSub, a, b => some (a - b)
  | .wrappingMul, a, b => some (a * b)
  | .rotateLeft, a, b => if b.toNat < 32 then some (a.rotateLeft b.toNat) else none

/-- The expression reads a variable; for an `if`, one of its two values does (its type is
theirs). -/
def Expr.hasVar : Expr → Bool
  | .var _ | .exponentField _ => true
  | .lit _ | .f32Lit _ _ => false
  | .paren a => a.hasVar
  | .bin _ a b | .method _ a b => a.hasVar || b.hasVar
  | .neg a | .asF32 a | .sqrt a | .trunc a | .floor a | .asU32 a | .fromBits a => a.hasVar
  | .ifElse _ _ _ t f => t.hasVar || f.hasVar

def Expr.eval (env : Env) : Expr → Option (BitVec 32)
  | .var n => (env.lookup n).map (·.2)
  | .lit n => if n < 2 ^ 32 then some (BitVec.ofNat 32 n) else none
  | .f32Lit _ _ => none
  | .paren a => a.eval env
  | .bin op a b => do op.apply (← a.eval env) (← b.eval env)
  | .method m r a => if r.hasVar then do m.apply (← r.eval env) (← a.eval env) else none
  | .neg _ | .asF32 _ | .sqrt _ | .trunc _ | .floor _ | .asU32 _ | .fromBits _ | .exponentField _ =>
    none
  | .ifElse op a b t f => do
    let x ← a.eval env
    let y ← b.eval env
    let vt ← t.eval env
    let vf ← f.eval env
    pure (if op.apply x y then vt else vf)

mutual
def Stmt.exec (env : Env) : Stmt → Option Env
  | .letMut n e => do pure ((n, true, ← e.eval env) :: env)
  | .letImm n e => do pure ((n, false, ← e.eval env) :: env)
  | .opAssign op n rhs => do
    let (mu, old) ← env.lookup n
    if mu then
      let r ← rhs.eval env
      let w ← op.apply old r
      pure (env.set n w)
    else none
  | .assign n rhs => do
    let (mu, _) ← env.lookup n
    if mu then
      let w ← rhs.eval env
      pure (env.set n w)
    else none
  | .forRange i n body =>
    if n < 2 ^ 32 then
      forRange
        (fun k e => (execStmts ((i, false, BitVec.ofNat 32 k) :: e) body).map (dropScope e)) n env
    else none

def execStmts (env : Env) : List Stmt → Option Env
  | [] => some env
  | s :: ss => do execStmts (← s.exec env) ss
end

/-- The value `f(arg)` returns. -/
def FnDef.eval (f : FnDef) (arg : BitVec 32) : Option (BitVec 32) := do
  let env ← execStmts [(f.param, false, arg)] f.body
  f.result.eval env

/-- The environment at the start of the body: each parameter bound, immutably, to its
argument. -/
def paramEnv (params : List String) (args : List (BitVec 32)) : Env :=
  (params.zip args).map fun (n, v) => (n, false, v)

/-- The value `f(args)` returns; `none` if the parameter names are not distinct or the
number of arguments is not the number of parameters. -/
def U32FnDef.eval (f : U32FnDef) (args : List (BitVec 32)) : Option (BitVec 32) :=
  if f.params.Nodup ∧ args.length = f.params.length then do
    let env ← execStmts (paramEnv f.params args) f.body
    f.result.eval env
  else none

/-! ## Semantics of the functions with several result words -/

/-- The words `f(args)` returns; `none` if the parameter names are not distinct or the
number of arguments is not the number of parameters. -/
def ArrayFnDef.eval (f : ArrayFnDef) (args : List (BitVec 32)) : Option (List (BitVec 32)) :=
  if f.params.Nodup ∧ args.length = f.params.length then do
    let env ← execStmts (paramEnv f.params args) f.body
    f.results.mapM (·.eval env)
  else none

mutual
/-- The names that the statement declares: with `let mut` or `let`, or as the pattern of a
`for` loop and in its body. -/
def Stmt.declNames : Stmt → List String
  | .letMut n _ | .letImm n _ => [n]
  | .opAssign _ _ _ | .assign _ _ => []
  | .forRange i _ body => i :: declNames body

/-- The names that the statements declare, in order, including those in loop bodies. -/
def declNames : List Stmt → List String
  | [] => []
  | .letMut n _ :: ss | .letImm n _ :: ss => n :: declNames ss
  | .opAssign _ _ _ :: ss | .assign _ _ :: ss => declNames ss
  | .forRange i c body :: ss => (Stmt.forRange i c body).declNames ++ declNames ss
end

/-- The words that `f(state)` leaves in the array `state`, whose words are `s` in order;
`none` if the bound names are not distinct, if `s`, the bindings and the stored elements do
not have the same number of words, or if the name of the reference is a bound name or is
declared in the body. -/
def InPlaceFnDef.run (f : InPlaceFnDef) (s : List (BitVec 32)) : Option (List (BitVec 32)) :=
  if f.loads.Nodup ∧ s.length = f.loads.length ∧ f.results.length = f.loads.length ∧
      f.state ∉ f.loads ∧ f.state ∉ declNames f.body then do
    let env ← execStmts (paramEnv f.loads s) f.body
    f.results.mapM (·.eval env)
  else none

/-! ## Semantics of the `f32` subset -/

section F32

variable {F : Type} (ops : Binary32Ops F)

/-- The `u32` value of a word in an `f32` expression: `x as u32` for an `f32` variable `x` is
`ops.toU32` of its value, and `a << b` shifts the word `a` by the `u32` value of `b`. Nothing
else is a word. -/
def Expr.evalWord (env : Env) (fenv : List (String × F)) : Expr → Option (BitVec 32)
  | .asU32 (.var x) => do ops.toU32 (← fenv.lookup x)
  | .paren a => a.evalWord env fenv
  | .bin .shl a b => do BinOp.shl.apply (← a.evalWord env fenv) (← b.eval env)
  | _ => none

/-- The value of an `f32` expression: `env` holds the `u32` variables, `fenv` the `f32`
ones, the head innermost. -/
def Expr.evalF32 (env : Env) (fenv : List (String × F)) : Expr → Option F
  | .var n => fenv.lookup n
  | .lit _ => none
  | .f32Lit m e => if Binary32.literalOk m e then some (ops.ofDecimal m e) else none
  | .paren a => a.evalF32 env fenv
  | .bin .add a b => do pure (ops.add (← a.evalF32 env fenv) (← b.evalF32 env fenv))
  | .bin .sub a b => do pure (ops.sub (← a.evalF32 env fenv) (← b.evalF32 env fenv))
  | .bin .mul a b => do pure (ops.mul (← a.evalF32 env fenv) (← b.evalF32 env fenv))
  | .bin .div a b => do pure (ops.div (← a.evalF32 env fenv) (← b.evalF32 env fenv))
  | .bin _ _ _ => none
  | .neg a => do pure (ops.neg (← a.evalF32 env fenv))
  | .method _ _ _ => none
  | .asF32 a => if a.hasVar then do pure (ops.ofU32 (← a.eval env)) else none
  | .sqrt a => if a.hasVar then do pure (ops.sqrt (← a.evalF32 env fenv)) else none
  | .trunc a => if a.hasVar then do pure (ops.trunc (← a.evalF32 env fenv)) else none
  | .floor a => if a.hasVar then do pure (ops.floor (← a.evalF32 env fenv)) else none
  | .asU32 _ => none
  | .fromBits a => do ops.ofBits (← a.evalWord ops env fenv)
  | .exponentField x => do pure (ops.ofU32 (← ops.exponentField (← fenv.lookup x)))
  | .ifElse .lt a b t f =>
    if a.hasVar || b.hasVar then do
      let x ← a.evalF32 env fenv
      let y ← b.evalF32 env fenv
      let vt ← t.evalF32 env fenv
      let vf ← f.evalF32 env fenv
      pure (if ops.lt x y then vt else vf)
    else none
  | .ifElse .eq _ _ _ _ => none

/-- The environments at the start of the body: each `u32` parameter bound, immutably, to
its argument (`.inl`), and each `f32` parameter to its argument (`.inr`). An argument of
the wrong type, or a different number of arguments, has none. -/
def bindParams : List (String × Ty) → List (BitVec 32 ⊕ F) → Option (Env × List (String × F))
  | [], [] => some ([], [])
  | (n, .u32) :: ps, .inl v :: as => do
    let (env, fenv) ← bindParams ps as
    pure ((n, false, v) :: env, fenv)
  | (n, .f32) :: ps, .inr x :: as => do
    let (env, fenv) ← bindParams ps as
    pure (env, (n, x) :: fenv)
  | _, _ => none

/-- Run the bindings `let x: f32 = e;`: each initializer is evaluated once, and its value is
bound in front of `fenv`. -/
def execLets (env : Env) : List (String × Expr) → List (String × F) → Option (List (String × F))
  | [], fenv => some fenv
  | (n, e) :: ls, fenv => do execLets env ls ((n, ← e.evalF32 ops env fenv) :: fenv)

/-- The value `f(args)` returns; `none` if the parameter names are not distinct, or the
arguments do not match the parameters in number and type. -/
def F32FnDef.evalF32 (f : F32FnDef) (args : List (BitVec 32 ⊕ F)) : Option F :=
  if (f.params.map (·.1)).Nodup then do
    let (env, fenv) ← bindParams f.params args
    let env ← execStmts env f.body
    let fenv ← execLets ops env f.lets fenv
    f.result.evalF32 ops env fenv
  else none

end F32

/-! ## Printer -/

/-- Printer rules. Each is a template (`paramSeparator` is fixed text between parameters);
together with `BinOp.token`, `Method.token`, `Ty.token`, the digits of literals (`Evidentc.decimalParts`
for `f32` literals) and the line break after each statement line, they are all the text the
printer adds. -/
def fnTemplate : String :=
  "pub fn $fn_name($param_name: $param_type) -> $return_type {\n$body    $result\n}"
def stmtLineTemplate : String := "    $stmt"
def letMutTemplate : String := "let mut $name = $init;"
def letTemplate : String := "let $name = $init;"
def litTemplate : String := "$digits$suffix"
def letF32Template : String := "let $name: $type = $init;"
def opAssignTemplate : String := "$name $op= $rhs;"
def assignTemplate : String := "$name = $rhs;"
def u32FnTemplate : String := "pub fn $fn_name($params) -> $return_type {\n$body    $result\n}"
def paramTemplate : String := "$param_name: $param_type"
def paramSeparator : String := ", "
def binTemplate : String := "$lhs $op $rhs"
def parenTemplate : String := "($expr)"
def negTemplate : String := "-$expr"
def f32LitTemplate : String := "$int.$frac"
def methodTemplate : String := "$receiver.$method($arg)"
def asF32Template : String := "$expr as f32"
def sqrtTemplate : String := "$receiver.sqrt()"
def truncTemplate : String := "$receiver.trunc()"
def floorTemplate : String := "$receiver.floor()"
def asU32Template : String := "$expr as u32"
def fromBitsTemplate : String := "f32::from_bits($expr)"
def exponentFieldTemplate : String := "(($var.to_bits() >> $shift) & $mask) as f32"
def arrayTypeTemplate : String := "[$elem_type; $len]"
def arrayTemplate : String := "[$elems]"
def elemSeparator : String := ", "
def inPlaceFnTemplate : String := "pub fn $fn_name($state: &mut $state_type) {\n$body    *$state = $result;\n}"
def loadTemplate : String := "let $name = $state[$index];"
def ifElseTemplate : String := "if $lhs $op $rhs { $if_true } else { $if_false }"
def forTemplate : String := "for $var in 0..$count$count_type {"
def blockEndTemplate : String := "}"

def BinOp.token : BinOp → String
  | .xor => "^"
  | .and => "&"
  | .or => "|"
  | .shl => "<<"
  | .shr => ">>"
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .rem => "%"

def CmpOp.token : CmpOp → String
  | .eq => "=="
  | .lt => "<"

def Method.token : Method → String
  | .wrappingAdd => "wrapping_add"
  | .wrappingSub => "wrapping_sub"
  | .wrappingMul => "wrapping_mul"
  | .rotateLeft => "rotate_left"

def Ty.token : Ty → String
  | .u32 => "u32"
  | .f32 => "f32"

def allBinOps : List BinOp := [.xor, .and, .or, .shl, .shr, .add, .sub, .mul, .div, .rem]
example : ∀ o : BinOp, o ∈ allBinOps := by intro o; cases o <;> decide
def allCmpOps : List CmpOp := [.eq, .lt]
example : ∀ o : CmpOp, o ∈ allCmpOps := by intro o; cases o <;> decide
def allMethods : List Method := [.wrappingAdd, .wrappingSub, .wrappingMul, .rotateLeft]
example : ∀ m : Method, m ∈ allMethods := by intro m; cases m <;> decide
def allTys : List Ty := [.u32, .f32]
example : ∀ t : Ty, t ∈ allTys := by intro t; cases t <;> decide

/-- An operand of a binary operator or of a comparison, the receiver of a method call and
the operand of `as` are parenthesized when they are a binary operation or an `if`
expression; the receiver of `.sqrt()`, `.trunc()` and `.floor()` also when it is an `as` cast (the
exponent field is one), since `x as f32.sqrt()` would read `f32.sqrt()` as the type; an operand of
a binary operator or of a comparison also when it is `e as u32`, since `x as u32 << 23u32` would
read `<` as the start of generic arguments of `u32`, and an operand of a comparison when it is the
exponent field, for the same reason with `f32`. A method call binds tighter than every binary operator, so it needs no
parentheses as an operand. The receiver of `.sqrt()`, `.trunc()` and `.floor()` is also
parenthesized when it is a negation, since a method call binds tighter than unary `-`: `-x.sqrt()`
is `-(x.sqrt())`. The operand of `-` is parenthesized when it is a binary operation, an `if`, an `as`
cast (`-x as f32` is `(-x) as f32`) or a negation (`--x` is linted by rustc's `double_neg`). -/
def Expr.print : Expr → String
  | .var n => n
  | .lit n => fill litTemplate [("digits", toString n), ("suffix", Ty.u32.token)]
  | .f32Lit m e =>
    let (i, f) := decimalParts m e
    fill f32LitTemplate [("int", i), ("frac", f)]
  | .paren a => fill parenTemplate [("expr", a.print)]
  | .bin op a b =>
    let operand (e : Expr) (s : String) : String :=
      match e with
      | .bin .. | .ifElse .. | .asU32 .. => fill parenTemplate [("expr", s)]
      | _ => s
    fill binTemplate [("lhs", operand a a.print), ("op", op.token), ("rhs", operand b b.print)]
  | .neg a =>
    let operand := match a with
      | .bin .. | .ifElse .. | .asF32 .. | .asU32 .. | .neg .. | .exponentField .. =>
        fill parenTemplate [("expr", a.print)]
      | _ => a.print
    fill negTemplate [("expr", operand)]
  | .method m r a =>
    let receiver := match r with
      | .bin .. | .ifElse .. => fill parenTemplate [("expr", r.print)]
      | _ => r.print
    fill methodTemplate [("receiver", receiver), ("method", m.token), ("arg", a.print)]
  | .asF32 a =>
    let operand := match a with
      | .bin .. | .ifElse .. => fill parenTemplate [("expr", a.print)]
      | _ => a.print
    fill asF32Template [("expr", operand)]
  | .sqrt a =>
    let receiver := match a with
      | .bin .. | .ifElse .. | .asF32 .. | .neg .. | .exponentField .. =>
        fill parenTemplate [("expr", a.print)]
      | _ => a.print
    fill sqrtTemplate [("receiver", receiver)]
  | .trunc a =>
    let receiver := match a with
      | .bin .. | .ifElse .. | .asF32 .. | .asU32 .. | .neg .. | .exponentField .. =>
        fill parenTemplate [("expr", a.print)]
      | _ => a.print
    fill truncTemplate [("receiver", receiver)]
  | .floor a =>
    let receiver := match a with
      | .bin .. | .ifElse .. | .asF32 .. | .asU32 .. | .neg .. | .exponentField .. =>
        fill parenTemplate [("expr", a.print)]
      | _ => a.print
    fill floorTemplate [("receiver", receiver)]
  | .asU32 a =>
    let operand := match a with
      | .bin .. | .ifElse .. => fill parenTemplate [("expr", a.print)]
      | _ => a.print
    fill asU32Template [("expr", operand)]
  | .fromBits a => fill fromBitsTemplate [("expr", a.print)]
  | .exponentField x =>
    let lit (n : Nat) := fill litTemplate [("digits", toString n), ("suffix", Ty.u32.token)]
    fill exponentFieldTemplate [("var", x), ("shift", lit 23), ("mask", lit 255)]
  | .ifElse op a b t f =>
    let operand (e : Expr) (s : String) : String :=
      match e with
      | .bin .. | .ifElse .. | .asU32 .. | .exponentField .. => fill parenTemplate [("expr", s)]
      | _ => s
    fill ifElseTemplate [("lhs", operand a a.print), ("op", op.token), ("rhs", operand b b.print),
      ("if_true", t.print), ("if_false", f.print)]

mutual
/-- The lines of a statement, without the indentation of the block it is in: one line, or for
a loop its header, the lines of its body each indented by `stmtLineTemplate`, and `}`. -/
def Stmt.lines : Stmt → List String
  | .letMut n e => [fill letMutTemplate [("name", n), ("init", e.print)]]
  | .letImm n e => [fill letTemplate [("name", n), ("init", e.print)]]
  | .opAssign op n rhs => [fill opAssignTemplate [("name", n), ("op", op.token), ("rhs", rhs.print)]]
  | .assign n rhs => [fill assignTemplate [("name", n), ("rhs", rhs.print)]]
  | .forRange i n body =>
    fill forTemplate [("var", i), ("count", toString n), ("count_type", Ty.u32.token)] ::
      ((stmtsLines body).map fun l => fill stmtLineTemplate [("stmt", l)]) ++ [blockEndTemplate]

/-- The lines of the statements, in order. -/
def stmtsLines : List Stmt → List String
  | [] => []
  | s :: ss => s.lines ++ stmtsLines ss
end

/-- The statement as text, its lines separated by line breaks. -/
def Stmt.print (s : Stmt) : String := "\n".intercalate s.lines

/-- The statements of a function body: each line indented by `stmtLineTemplate` and ended by
a line break. -/
def bodyText (ss : List Stmt) : String :=
  String.join ((stmtsLines ss).map fun l => fill stmtLineTemplate [("stmt", l)] ++ "\n")

def FnDef.print (f : FnDef) : String :=
  fill fnTemplate [("fn_name", f.name), ("param_name", f.param), ("param_type", f.paramTy.token),
    ("return_type", f.retTy.token),
    ("body", bodyText f.body),
    ("result", f.result.print)]

def U32FnDef.print (f : U32FnDef) : String :=
  let params := f.params.map fun p =>
    fill paramTemplate [("param_name", p), ("param_type", Ty.u32.token)]
  fill u32FnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("return_type", Ty.u32.token),
    ("body", bodyText f.body),
    ("result", f.result.print)]

def F32FnDef.print (f : F32FnDef) : String :=
  let params := f.params.map fun (p, t) =>
    fill paramTemplate [("param_name", p), ("param_type", t.token)]
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)] ++ "\n"
  let lets := f.lets.map fun (n, e) =>
    fill letF32Template [("name", n), ("type", Ty.f32.token), ("init", e.print)]
  fill u32FnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("return_type", Ty.f32.token),
    ("body", bodyText f.body ++ String.join (lets.map line)),
    ("result", f.result.print)]

/-- `[u32; n]`. -/
def arrayType (n : Nat) : String :=
  fill arrayTypeTemplate [("elem_type", Ty.u32.token), ("len", toString n)]

/-- `[e1, ..., eN]`. -/
def arrayPrint (es : List Expr) : String :=
  fill arrayTemplate [("elems", elemSeparator.intercalate (es.map (·.print)))]

def ArrayFnDef.print (f : ArrayFnDef) : String :=
  let params := f.params.map fun p =>
    fill paramTemplate [("param_name", p), ("param_type", Ty.u32.token)]
  fill u32FnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("return_type", arrayType f.results.length),
    ("body", bodyText f.body),
    ("result", arrayPrint f.results)]

def InPlaceFnDef.print (f : InPlaceFnDef) : String :=
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)] ++ "\n"
  let loads := (f.loads.zip (List.range f.loads.length)).map fun (n, i) =>
    fill loadTemplate [("name", n), ("state", f.state), ("index", toString i)]
  fill inPlaceFnTemplate [("fn_name", f.name), ("state", f.state),
    ("state_type", arrayType f.results.length),
    ("body", String.join (loads.map line) ++ bodyText f.body),
    ("result", arrayPrint f.results)]

#guard (Expr.bin .xor (.var "x") (.bin .shl (.var "x") (.lit 3))).print = "x ^ (x << 3u32)"
#guard (Expr.bin .div (.paren (.f32Lit 124062 8)) (.paren (.var "x"))).print = "(0.00124062) / (x)"
#guard (FnDef.mk "f" "x" .f32 .f32 [] (.bin .mul (.var "x") (.f32Lit 10000 1))).print =
  "pub fn f(x: f32) -> f32 {\n    x * 1000.0\n}"
#guard (FnDef.mk "f" "x" .u32 .u32 [.letMut "y" (.var "x")] (.var "y")).print =
  "pub fn f(x: u32) -> u32 {\n    let mut y = x;\n    y\n}"
#guard (U32FnDef.mk "f" ["a", "b"] [.letMut "y" (.var "a"), .assign "y" (.var "b")] (.var "y")).print =
  "pub fn f(a: u32, b: u32) -> u32 {\n    let mut y = a;\n    y = b;\n    y\n}"
#guard (U32FnDef.mk "f" ["a", "b"] [.letMut "y" (.var "a"), .assign "y" (.var "b")] (.var "y")).eval
  [1, 2] = some 2
#guard (U32FnDef.mk "f" ["a", "a"] [] (.var "a")).eval [1, 2] = none
-- `let` binds immutably: reading it is reading the value, assigning it has no value (E0384).
#guard (U32FnDef.mk "f" ["a", "b"] [.letImm "y" (.bin .xor (.var "a") (.var "b"))] (.var "y")).print =
  "pub fn f(a: u32, b: u32) -> u32 {\n    let y = a ^ b;\n    y\n}"
#guard (U32FnDef.mk "f" ["a", "b"] [.letImm "y" (.bin .xor (.var "a") (.var "b"))] (.var "y")).eval
  [1, 3] = some 2
#guard (U32FnDef.mk "f" ["a", "b"] [.letImm "y" (.var "a"), .assign "y" (.var "b")] (.var "y")).eval
  [1, 2] = none
#guard (Expr.method .wrappingAdd (.method .rotateLeft (.method .wrappingAdd (.var "a") (.var "b"))
  (.lit 7)) (.var "a")).print = "a.wrapping_add(b).rotate_left(7u32).wrapping_add(a)"
#guard (Expr.bin .xor (.method .wrappingMul (.bin .xor (.var "x") (.lit 1)) (.lit 3)) (.var "y")).print =
  "(x ^ 1u32).wrapping_mul(3u32) ^ y"
#guard (U32FnDef.mk "f" ["a"] [] (.method .wrappingMul (.var "a") (.lit 65536))).eval [65537] = some 65536
#guard (U32FnDef.mk "f" ["a"] [] (.method .rotateLeft (.var "a") (.lit 31))).eval [3] = some 0x80000001
#guard (U32FnDef.mk "f" ["a"] [] (.method .rotateLeft (.var "a") (.lit 32))).eval [3] = none
#guard (U32FnDef.mk "f" ["a"] [] (.method .wrappingAdd (.lit 5) (.var "a"))).eval [3] = none
#guard (U32FnDef.mk "f" ["a", "b"] [.assign "a" (.var "b")] (.var "a")).eval [1, 2] = none
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .or (.bin .and (.var "a") (.var "b")) (.lit 1))).eval
  [6, 3] = some 3
#guard (Expr.bin .or (.bin .and (.var "a") (.var "b")) (.lit 1)).print = "(a & b) | 1u32"
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .rem (.var "a") (.var "b"))).eval [100, 7] = some 2
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .rem (.var "a") (.var "b"))).eval [100, 0] = none
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .div (.var "a") (.var "b"))).eval [100, 7] = some 14
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .div (.var "a") (.var "b"))).eval [100, 0] = none
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .shl (.var "a") (.var "b"))).eval [1, 31] = some 0x80000000
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .shr (.var "a") (.var "b"))).eval [1, 32] = none
#guard (Expr.bin .shr (.var "a") (.bin .and (.var "k") (.lit 31))).print = "a >> (k & 31u32)"
#guard (Expr.bin .rem (.var "r") (.ifElse .eq (.var "b") (.lit 0) (.lit 1) (.var "b"))).print =
  "r % (if b == 0u32 { 1u32 } else { b })"
#guard (Expr.ifElse .lt (.bin .xor (.var "a") (.var "b")) (.var "t") (.lit 0) (.lit 1)).print =
  "if (a ^ b) < t { 0u32 } else { 1u32 }"
#guard (U32FnDef.mk "f" ["a", "b"] [] (.ifElse .lt (.var "a") (.var "b") (.lit 1) (.lit 0))).eval
  [0xFFFFFFFF, 1] = some 0
#guard (U32FnDef.mk "f" ["a", "b"] [] (.ifElse .eq (.var "a") (.var "b") (.var "a") (.lit 9))).eval
  [3, 3] = some 3
-- Both values of an `if` are evaluated: a `%` by zero in the value not taken has no value.
#guard (U32FnDef.mk "f" ["a", "b"] [] (.ifElse .eq (.var "b") (.lit 0) (.lit 1)
  (.bin .rem (.var "a") (.var "b")))).eval [5, 0] = none
-- An `if` of two literals is not a receiver with a type.
#guard (U32FnDef.mk "f" ["a", "b"] [] (.method .wrappingAdd (.ifElse .lt (.var "a") (.var "b") (.lit 1)
  (.lit 0)) (.var "a"))).eval [1, 2] = none

#guard (F32FnDef.mk "f" [("x", .u32), ("y", .f32)] [.letMut "z" (.var "x")] []
  (.bin .add (.asF32 (.bin .shr (.var "z") (.lit 8))) (.paren (.var "y")))).print =
  "pub fn f(x: u32, y: f32) -> f32 {\n    let mut z = x;\n    (z >> 8u32) as f32 + (y)\n}"
#guard (F32FnDef.mk "f" [("x", .u32)] [] [] (.bin .mul (.asF32 (.var "x")) (.f32Lit 5 1))).evalF32
  Binary32.rne [.inl 3] = some 0x3FC00000
#guard (F32FnDef.mk "f" [("x", .u32)] [] [] (.asF32 (.lit 3))).evalF32 Binary32.rne [.inl 3] = none
#guard (F32FnDef.mk "f" [("x", .u32), ("y", .f32)] [] []
  (.bin .add (.sqrt (.asF32 (.var "x"))) (.sqrt (.bin .mul (.var "y") (.var "y"))))).print =
  "pub fn f(x: u32, y: f32) -> f32 {\n    (x as f32).sqrt() + (y * y).sqrt()\n}"
#guard (F32FnDef.mk "f" [("y", .f32)] [] [] (.sqrt (.var "y"))).evalF32 Binary32.rne [.inr 0x40800000] =
  some 0x40000000
#guard (F32FnDef.mk "f" [("y", .f32)] [] [] (.sqrt (.f32Lit 4 0))).evalF32 Binary32.rne [.inr 0] = none
#guard (F32FnDef.mk "f" [("t", .f32)] [] []
  (.bin .mul (.trunc (.var "t")) (.fromBits (.bin .shl (.asU32 (.var "t")) (.lit 23))))).print =
  "pub fn f(t: f32) -> f32 {\n    t.trunc() * f32::from_bits((t as u32) << 23u32)\n}"
#guard (F32FnDef.mk "f" [("t", .f32)] [] []
  (.bin .mul (.trunc (.var "t")) (.fromBits (.bin .shl (.asU32 (.var "t")) (.lit 23))))).evalF32
  Binary32.rne [.inr 0x43008000] = some 0x43800000
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.fromBits (.asU32 (.var "t")))).evalF32
  Binary32.rne [.inr 0x4F800000] = none
-- The exponent field: printed with its own parentheses; parenthesized as an operand of `-`, as a
-- receiver and as an operand of a comparison; `3.0` gives `128`, `+∞` no value.
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.bin .sub (.exponentField "t") (.f32Lit 127 0))).print =
  "pub fn f(t: f32) -> f32 {\n    ((t.to_bits() >> 23u32) & 255u32) as f32 - 127.\n}"
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.ifElse .lt (.exponentField "t") (.var "t")
  (.neg (.exponentField "t")) (.floor (.exponentField "t")))).print =
  "pub fn f(t: f32) -> f32 {\n    if (((t.to_bits() >> 23u32) & 255u32) as f32) < t " ++
  "{ -(((t.to_bits() >> 23u32) & 255u32) as f32) } else { (((t.to_bits() >> 23u32) & 255u32) as f32).floor() }\n}"
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.exponentField "t")).evalF32 Binary32.rne [.inr 0x40400000] =
  some 0x43000000
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.exponentField "t")).evalF32 Binary32.rne [.inr 0x7F800000] =
  none
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.exponentField "u")).evalF32 Binary32.rne [.inr 0x40400000] =
  none
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.trunc (.f32Lit 25 1))).evalF32 Binary32.rne [.inr 0] = none
#guard (F32FnDef.mk "f" [("t", .f32)] [] []
  (.bin .sub (.var "t") (.floor (.bin .mul (.var "t") (.f32Lit 4 0))))).print =
  "pub fn f(t: f32) -> f32 {\n    t - (t * 4.).floor()\n}"
-- Unary minus: a method call binds tighter, so a negated receiver is parenthesized and a negated
-- call is not; `--` and `-x as f32` are never printed.
#guard (Expr.sqrt (.neg (.var "x"))).print = "(-x).sqrt()"
#guard (Expr.trunc (.neg (.var "x"))).print = "(-x).trunc()"
#guard (Expr.floor (.neg (.var "x"))).print = "(-x).floor()"
#guard (Expr.neg (.sqrt (.var "x"))).print = "-x.sqrt()"
#guard (Expr.neg (.neg (.var "x"))).print = "-(-x)"
#guard (Expr.neg (.asF32 (.var "n"))).print = "-(n as f32)"
#guard (Expr.neg (.bin .add (.var "a") (.var "b"))).print = "-(a + b)"
#guard (Expr.bin .sub (.var "a") (.neg (.var "b"))).print = "a - -b"
#guard (Expr.neg (.f32Lit 15 1)).print = "-1.5"
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.neg (.f32Lit 15 1))).evalF32 Binary32.rne [.inr 0] =
  some 0xBFC00000
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.neg (.var "t"))).evalF32 Binary32.rne [.inr 0] =
  some 0x80000000
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.floor (.var "t"))).evalF32 Binary32.rne [.inr 0xBF000000] =
  some 0xBF800000
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.floor (.f32Lit 25 1))).evalF32 Binary32.rne [.inr 0] = none
#guard (F32FnDef.mk "f" [("x", .u32)] [] [] (.asF32 (.var "x"))).evalF32 Binary32.rne [.inr 3] = none
#guard (F32FnDef.mk "f" [("w", .f32)] [] [("x", .bin .div (.paren (.var "w")) (.paren (.f32Lit 10000 1)))]
  (.bin .mul (.paren (.var "x")) (.paren (.var "x")))).print =
  "pub fn f(w: f32) -> f32 {\n    let x: f32 = (w) / (1000.0);\n    (x) * (x)\n}"
#guard (F32FnDef.mk "f" [("w", .f32)] [] [("x", .bin .div (.paren (.var "w")) (.paren (.f32Lit 10000 1)))]
  (.bin .mul (.paren (.var "x")) (.paren (.var "x")))).evalF32 Binary32.rne [.inr 0x447A0000] =
  some 0x3F800000
-- A binding cannot read a later one.
#guard (F32FnDef.mk "f" [("w", .f32)] [] [("y", .var "x"), ("x", .var "w")] (.var "y")).evalF32
  Binary32.rne [.inr 0x447A0000] = none

#guard (ArrayFnDef.mk "f" ["a", "b"] [.letMut "y" (.bin .xor (.var "a") (.var "b"))]
  [.var "y", .bin .shl (.var "a") (.lit 1)]).print =
  "pub fn f(a: u32, b: u32) -> [u32; 2] {\n    let mut y = a ^ b;\n    [y, a << 1u32]\n}"
#guard (ArrayFnDef.mk "f" ["a", "b"] [.letMut "y" (.bin .xor (.var "a") (.var "b"))]
  [.var "y", .bin .shl (.var "a") (.lit 1)]).eval [5, 3] = some [6, 10]
#guard (ArrayFnDef.mk "f" ["a"] [] [.var "a"]).eval [5, 3] = none
#guard (InPlaceFnDef.mk "f" "state" ["a", "b"] [.letMut "y" (.bin .xor (.var "a") (.var "b"))]
  [.var "y", .var "a"]).print =
  "pub fn f(state: &mut [u32; 2]) {\n    let a = state[0];\n    let b = state[1];\n" ++
  "    let mut y = a ^ b;\n    *state = [y, a];\n}"
#guard (InPlaceFnDef.mk "f" "state" ["a", "b"] [.letMut "y" (.bin .xor (.var "a") (.var "b"))]
  [.var "y", .var "a"]).run [5, 3] = some [6, 5]
-- The array, the bindings and the stored elements must have the same number of words.
#guard (InPlaceFnDef.mk "f" "state" ["a", "b"] [] [.var "a", .var "b"]).run [5] = none
#guard (InPlaceFnDef.mk "f" "state" ["a", "b"] [] [.var "a"]).run [5, 3] = none
-- A binding or a declaration that shadows the reference, or a read of the reference.
#guard (InPlaceFnDef.mk "f" "state" ["state"] [] [.var "state"]).run [5] = none
#guard (InPlaceFnDef.mk "f" "state" ["a"] [.letMut "state" (.var "a")] [.var "a"]).run [5] = none
#guard (InPlaceFnDef.mk "f" "state" ["a"] [] [.var "state"]).run [5] = none

-- `for`: `s` gets `a + 0 + 1 + 2 + 3`; the body's `let mut` is gone after each run.
#guard (ArrayFnDef.mk "f" ["a"] [.letMut "s" (.var "a"),
  .forRange "i" 4 [.letMut "t" (.var "i"), .assign "s" (.method .wrappingAdd (.var "s") (.var "t"))]]
  [.var "s"]).print =
  "pub fn f(a: u32) -> [u32; 1] {\n    let mut s = a;\n    for i in 0..4u32 {\n" ++
  "        let mut t = i;\n        s = s.wrapping_add(t);\n    }\n    [s]\n}"
#guard (ArrayFnDef.mk "f" ["a"] [.letMut "s" (.var "a"),
  .forRange "i" 4 [.letMut "t" (.var "i"), .assign "s" (.method .wrappingAdd (.var "s") (.var "t"))]]
  [.var "s"]).eval [10] = some [16]
#guard (ArrayFnDef.mk "f" ["a"] [.forRange "i" 4 [.letMut "t" (.var "i")]] [.var "t"]).eval [10] = none
#guard (ArrayFnDef.mk "f" ["a"] [.forRange "i" 4 [.assign "i" (.var "a")]] [.var "a"]).eval [10] = none
#guard (ArrayFnDef.mk "f" ["a"] [.letMut "s" (.var "a"), .forRange "i" (2 ^ 32) []] [.var "s"]).eval [10] =
  none
#guard (Stmt.forRange "i" 2 [.forRange "j" 3 [.assign "s" (.var "j")]]).print =
  "for i in 0..2u32 {\n    for j in 0..3u32 {\n        s = j;\n    }\n}"
-- A `let mut` in a loop body is a declared name, for the in-place function's reference.
#guard (InPlaceFnDef.mk "f" "state" ["a"] [.forRange "i" 1 [.letMut "state" (.var "a")]] [.var "a"]).run [5]
  = none
#guard (InPlaceFnDef.mk "f" "state" ["a"] [.forRange "i" 1 [.letImm "state" (.var "a")]] [.var "a"]).run [5]
  = none

end Evidentc.Rust
