import Evidentc.Template
import Evidentc.Target.Binary32
import Evidentc.Target.Loop

/-!
# A WGSL AST for small `u32` and `f32` subsets, their semantics and the printer

A typed target for generators that emit WGSL (or WESL that uses no WESL-only syntax).
The AST covers two small subsets of WGSL. The `u32` subset: a function with one `u32`
parameter and a `u32` result (`FnDef`), or with any number of `u32` parameters and a `u32`
result (`U32FnDef`), function-scope `var` and `let` declarations with an initializer,
assignments `x = e;`, the binary operators `^`, `&`, `|`, `<<`, `>>`, `+`, `-`, `*`, `/` and `%`, the built-in
function `select(f, t, a == b)` and `select(f, t, a < b)`, variables and `u32` literals such
as `13u`, the loop `for (var i = 0u; i < Nu; i++) { ... }` with a literal count `N` and no
`break`, and a final `return e;`. The `f32` subset: a function with
`u32` and `f32` parameters and an `f32` result (`F32FnDef`), whose body is `u32` statements as
above followed by `f32` value declarations `let x: f32 = e;`, and whose `return e;` and
declaration initializers are built from the binary operators `+`, `-`, `*` and `/`, the `f32`
parameters and declarations, decimal literals such as `1000.0`, the square root `sqrt(e)`,
the integer part `trunc(e)`, the floor `floor(e)`, the conversion `f32(e)` of a `u32` expression, the value
`bitcast<f32>(w)` of a word `w`, which is `u32(x)` (an `f32` variable converted to `u32`)
shifted left by literals, the biased exponent field `f32((bitcast<u32>(x) >> 23u) & 255u)` of an
`f32` variable `x`, `select(f, t, a < b)` on `f32` operands, and parentheses. Functions with several `u32` result words: a function
with `u32` parameters that returns an array (`ArrayFnDef`,
`fn f(p: u32, ...) -> array<u32, N> { ...; return array<u32, N>(e1, ..., eN); }`), and a
function that updates an array through a pointer (`InPlaceFnDef`,
`fn f(state: ptr<function, array<u32, N>>) { let p = (*state)[0u]; ...;
*state = array<u32, N>(e1, ..., eN); }`), both with `u32` statements as above. It grows only
when a generator needs more. Lowerings from a model to
this AST, and the proofs that they preserve the model's meaning, belong to the generator
that defines the model.

## Semantics of the `u32` subset

`FnDef.eval` and `U32FnDef.eval` give the value the function returns, as
`Option (BitVec 32)`; `none` means the program is rejected or has no defined result. Every value has WGSL type `u32`.
The `f32` constructs (decimal literals and `f32(e)`) are not given a `u32` value; `(e)`
denotes `e`. What the semantics assumes about WGSL (from the WGSL specification, W3C
Candidate Recommendation Draft, 28 November 2026,
<https://www.w3.org/TR/2026/CRD-WGSL-20261128/>, not proven here):

* `a ^ b`, `a & b` and `a | b` on `u32` are bitwise exclusive or, and and or (§ 8.10 Bit
  Expressions). They cannot overflow, so they are given a value on const-expressions too.
  The grammar does not let `^`, `&` and `|` be mixed without parentheses, and gives them only
  unary expressions as right operands (`bitwise_expression`, § 8.19 Expression Grammar
  Summary); the printer parenthesizes every operand that is a binary operation;
* `a % b` on `u32` is the remainder of unsigned division when `b` is not `0` (§ 8.8
  Arithmetic Expressions: "the integer r such that e1 = q × e2 + r, where q is an integer and
  0 ≤ r < e2"). When `b` is `0`, it is a shader-creation error if `b` is a const-expression,
  a pipeline-creation error if `b` is an override-expression, and `0` otherwise (§ 8.8). The
  semantics gives `%` by zero no value, which for a run-time divisor is stricter than WGSL,
  never more permissive. It cannot overflow, so a `%` of two const-expressions is given a
  value (its divisor is then a non-zero constant whenever it has one);
* `a / b` on `u32` is the quotient of unsigned division, rounded toward zero, when `b` is
  not `0` (§ 8.8, integer division). When `b` is `0`, it is a
  shader-creation error if `b` is a const-expression, a pipeline-creation error if `b` is an
  override-expression, and `a` otherwise (§ 8.8). The semantics gives `/` by zero no value,
  stricter than WGSL, never more permissive. `/` is an operator of `f32` too, so, like `+`
  and `*`, it is given a value only when an operand reads a variable (`BinOp.canOverflow`),
  which for `u32` is stricter than WGSL;
* `a == b` and `a < b` on `u32` are `bool` values: equality and the unsigned order (§ 8.9
  Comparison Expressions);
* `select(f, t, c)` is `t` when the `bool` `c` is true, and `f` otherwise (§ 17.3.3 select:
  "Returns t when cond is true, and f otherwise"; the value when the condition holds is the
  second argument, not the first as in a C conditional expression). It is a function call,
  so its three arguments are evaluated, from left to right (§ 11.2 Function Calls), and
  there is no branch; the semantics evaluates all of them and gives no value when one has
  none. The condition is printed as a comparison of two `u32` expressions. A `select` reads a
  variable, and so is not a const-expression, when one of its arguments does (§ 8.1.1: a
  const-expression has only identifiers that resolve to const-declarations or
  const-functions, and `select` is a const-function);
* `a + b`, `a - b` and `a * b` on `u32` are addition, subtraction and multiplication (§ 8.8
  Arithmetic Expressions) modulo `2^32`: "Expressions on concrete integer types that overflow
  produce a result that is modulo 2^bitwidth" (§ 6.2.3 Integer Types);
* `a + b`, `a - b` and `a * b` are given a value only when one of their operands reads a
  variable, that is, when the expression is not a const-expression (§ 8.1.1). That
  version of the specification gives an overflowing concrete integer const-expression
  the wrapped value too (§ 6.2.3; § 6.2.1 has the example `-1 * i32(-2147483648)`, which
  "does not result in a shader-creation error"), and naga 30.0.2 accepts
  `4294967295u + 1u`. The rule here keeps the emitted code independent of how an
  implementation evaluates such a constant; it is stricter than WGSL, never more
  permissive;
* `a << b` and `a >> b` on `u32` with `b < 32` are the logical shifts of `BitVec 32`
  (bits shifted out are discarded, `>>` on an unsigned type fills with zeros);
* a shift by 32 or more is not given a value. WGSL makes a shift amount that is a
  const-expression of 32 or more a shader-creation error (naga rejects it), makes an
  override-expression one a pipeline-creation error, and takes a run-time amount modulo 32. The semantics returns
  `none` for every such shift, so a theorem that concludes `some` also shows that no such
  shift is evaluated. For a run-time amount this is stricter than WGSL, never more
  permissive;
* a literal `nu` denotes its value as a `u32`; a literal of `2^32` or more (a
  shader-creation error in WGSL) is not given a value;
* WGSL has further shader-creation rules for a shift whose left operand is itself a
  const-expression (bits shifted out of a constant). They are not modelled: the
  semantics treats such a shift like any other. A lowering that wants them to be
  irrelevant keeps the left operand of every shift a variable;
* reading a variable reads the innermost binding with that name; an assignment needs a
  `var` binding (a function parameter cannot be assigned); `var x = e;` takes the type
  of `e`, which is `u32` here. `let x = e;` declares a value of the type of `e` that cannot be
  assigned (§ 7.4 Value Declarations, let-declaration); it is not a const-declaration, so an
  expression that reads it is not a const-expression (§ 8.1.1);
* the parameters of a function are bindings of the arguments that cannot be assigned. A
  function whose parameter names are not distinct (a shader-creation error), or a call
  with a number of arguments other than the number of parameters, is not given a value;
* `return e;` ends the function with the value of `e`. It is the last statement of the
  function body and the only `return`;
* `for (var i = 0u; i < Nu; i++) { body }`, with `N` an integer literal below `2^32`, runs
  `body` `N` times, the `k`-th time (from `0`) with `i` holding `k`, each time on the
  variables as the previous time left them. § 9.4.4 For Statement desugars it to
  `{ var i = 0u; loop { if !(i < Nu) { break; } body continuing { i++; } } }`: the
  initializer runs once, the condition is checked before each run of the body, and the update
  `i++` (§ 9.3 Increment and Decrement Statements) runs after it (§ 9.4.3 Loop Statement,
  § 9.4.9 Continuing Statement), so `i` takes the values `0` to `N`, and the body runs for `0`
  to `N - 1`; `i` never wraps, since `N < 2^32`. The body is a compound statement whose
  declarations are made anew in each iteration and are in scope until the end of the body
  (§ 9.4.4: "each new iteration creates a new instance of the variable"); an assignment to a
  variable declared before the loop changes that variable. The body here has no `break`,
  `continue` or `return`. The semantics runs the iterations with `Evidentc.forRange`, which
  recurses on `N`, binds `i` to `k` for the `k`-th run, and drops the declarations of each run
  with `Evidentc.dropScope`. It is stricter than WGSL, never more permissive, in two ways:
  `i` is bound so that it cannot be assigned (in WGSL it is a `var`, and an assignment in the
  body would change the number of iterations), so a body that assigns `i` has no value; and a
  body that declares the name `i` (anywhere, also in a nested loop) has no value. The
  specification keeps such a declaration apart from the loop's `i` ("Desugaring will rename
  identifiers declared in the body as needed to ensure all identifiers in the update_part
  still resolve to the same declarations", § 9.4.4; naga 30.0.2 accepts it), but the printed
  code should not depend on an implementation doing that renaming. A count of `2^32` or more
  is not given a value (`Nu` would not be a `u32` literal).

## Uniformity

A loop of this subset does not make control flow non-uniform (§ 15.2 Uniformity). Read
against the specification, not proven and not tested: the uniformity analysis is not
modelled here, and naga 30.0.2 does not check it (it accepts the example of § 15.2.10.4
Uniformity in a Loop, which the specification gives as invalid, with naga-cli 30.0.2 on a
file holding it). The argument, on the desugared form of § 9.4.4:

* the condition `i < Nu` reads only `i` and a literal. The value analysis of function-scope
  variables (§ 15.2.5 Function-scope Variable Value Analysis) gives `i` the values that reach
  it: the initializer `0u` and the update `i++`, which reads only `i`; the body does not
  assign `i` (the semantics gives such a body no value). So the condition is uniform when
  control flow is uniform at the loop, and the `if !(i < Nu) { break; }` of the desugaring
  branches the same way in every invocation (§ 15.2.6 Uniformity Rules for Statements, the
  rules for `if` and `break`);
* the body has no `break`, `continue`, `return` or user-defined function call (the built-in
  `select` that the IR's `select` prints to has no uniformity requirement), only declarations,
  assignments and nested loops of the same form, whose behavior (§ 9.7 Statements Behavior
  Analysis) is {Next}. By the rule for `loop { s1 continuing { s2 } }` whose `s1` has a
  behavior that intersects {Next, Continue} and does not contain Return (§ 15.2.6), the
  control flow after the loop is the control flow before it ("When the whole loop has
  behavior {Next}, we assume any control flow divergence is resolved by the time the loop
  ends").

So a function of this subset may be called where uniform control flow is required, and leaves
control flow at its call site as uniform as it was, as for a function without a loop. What
needs care in WGSL, a loop whose exit depends on a non-uniform value (such as the `break` on
`local_invocation_index` in the example of § 15.2.10.4), cannot be written in this AST: the
only loop is the one above, whose count is a literal.

## Semantics of the functions with several result words

`ArrayFnDef.eval` gives the words the function returns, as `Option (List (BitVec 32))`, and
`InPlaceFnDef.run` gives the words that the function leaves in the array that its pointer
argument points to. Statements and expressions are evaluated as in the `u32` subset. What
the semantics says about WGSL (the version cited above):

* `array<u32, N>` is a fixed-size array of `N` `u32` elements, at indices `0` to `N - 1`;
  `N` must be greater than zero (§ 6.2.9 Array Types). It is constructible (§ 6.2.12
  Constructible Types), so it may be the return type of a function (§ 11.1 Declaring a
  User-defined Function, § 11.4 Restrictions on Functions). The functions are given a
  value only when they have at least one result;
* `array<u32, N>(e1, ..., eN)` is the array of the values of `e1`, ..., `eN` (§ 17.1.2.1
  array, a value constructor built-in function; `N` is printed as the number of arguments,
  so the types agree). The semantics evaluates the arguments from left to right; they have
  no side effects here, so the order does not change the value;
* `return e;` with `e` of type `array<u32, N>` ends the function with that array value
  (§ 9.4.10 Return Statement);
* in `InPlaceFnDef`, the parameter `state: ptr<function, array<u32, N>>` is a pointer to an
  array of `N` words in the `function` address space, whose access mode is `read_write`
  (§ 6.5.3 Reference and Pointer Types, § 14.3 Address Spaces; a function parameter may
  have a pointer type, § 11.4). `*state` is the reference to that array (§ 8.15 Indirection
  Expression), `(*state)[iu]` with `i < N` the reference to element `i` (§ 8.5.3 Array Access
  Expression; an index that is a const-expression outside `[0, N - 1]` is a
  shader-creation error), and `let x = (*state)[iu];` binds `x` to the value loaded from it
  (§ 7.2.3 let Declarations, and the Load Rule of § 6.5.8). The function prints one such
  `let` for each word, in order. `*state = array<u32, N>(...);` evaluates the reference,
  then the value, then writes the value to the whole array (§ 9.2.1 Simple Assignment), so
  the caller's variable holds the stored words when the function returns. Nothing else in
  the function reads or writes the array;
* a name may be declared once in the function's scope (§ 5 Declaration and Scope: two
  declarations must not have the same name and the same end of scope); the parameters and
  the declarations in the function body end at the end of the body. The functions are given
  a value only when the names that the body declares are distinct and differ from the
  parameters (and, in `InPlaceFnDef`, from the names bound to the words, which are
  declarations of the body too). The `u32` subset above does not check this for `U32FnDef`;
  naga reports such a redefinition;
* the in-place function is also given a value only when the array has as many words as
  there are bindings and stored elements. An expression that reads the pointer itself has
  no value (it is not bound in the environment).

## Semantics of the `f32` subset

`F32FnDef.evalF32 ops` gives the value the function returns, as `Option F`, where `F` and
`ops : Binary32Ops F` are a carrier of `f32` values and its operations
(`Evidentc.Binary32Ops`). The semantics holds for every instance. Arguments are `.inl v` for
a `u32` parameter and `.inr x` for an `f32` parameter; the `u32` parameters and statements
are evaluated as in the `u32` subset, and the `f32` parameters are kept apart, in a list of
(name, value). What the semantics says about WGSL:

* `a + b`, `a - b`, `a * b` and `a / b` on `f32` are `ops.add a b`, `ops.sub a b`,
  `ops.mul a b` and `ops.div a b`, `f32(e)` on a `u32` value is `ops.ofU32 e`
  (§ 17.1.2.4), and `sqrt(e)` is `ops.sqrt e` (§ 17.5.58), each a function of its operands;
* `-e` on `f32` is `ops.neg e` (§ 8.8 Arithmetic Expressions, negation), on every operand, a
  literal included: WGSL has no negative literal token, so `-1.5` is the negation of `1.5`. When
  `e` is a literal, `-e` is a const-expression, evaluated in `AbstractFloat`, where negation is
  exact and cannot overflow; the value is then converted to `f32` as the literal's own value
  would be, rounding up or down, which is the same set of values mirrored. With
  `ops = Binary32.rne` it is `Binary32.neg`, the sign bit flipped. Under the Finite Math
  Assumption (§ 15.7.2) the sign of a zero may be ignored and a NaN may be an indeterminate value,
  so `-(+0)` may be `+0` on a GPU, as for the other operations;
* `sqrt(e)` is given a value only when `e` reads a variable, so that it is not a
  const-expression either;
* `trunc(e)` is `ops.trunc e` (§ 17.5.63: the nearest whole number whose magnitude is at most
  that of `e`), given a value only when `e` reads a variable, as for `sqrt(e)`;
* `floor(e)` is `ops.floor e` (§ 17.5.31: the floor of `e`), given a value only when `e` reads a
  variable, as for `trunc(e)`. WGSL's built-in `fract` (§ 17.5.33, `e - floor(e)`) is not part of
  this subset; the fractional part is printed as that subtraction;
* `bitcast<f32>(w)` (§ 17.2.1) is `ops.ofBits v`, where `v` is the `u32` value of the word `w`:
  `u32(x)` for an `f32` variable `x` (§ 17.1.2.16, § 15.7.6) is `ops.toU32 x`, and `a << b` of
  a word `a` and a `u32` expression `b` is evaluated as in the `u32` subset
  (`Expr.evalWord`). `u32(x)` is given a value only for a variable `x`, so it is never a
  const-expression;
* `f32((bitcast<u32>(x) >> 23u) & 255u)` for an `f32` variable `x` (one node,
  `Expr.exponentField`) is `ops.ofU32 v`, where `v` is `ops.exponentField x`, the biased exponent
  field of `x`; it reads a variable, so it is never a const-expression. With `ops = Binary32.rne`
  it has a value only where `x` is finite (`Binary32.exponentField`), where it is the integer `E`
  from `0` to `254`: `bitcast<u32>` (§ 17.2.1) reinterprets the bits of an `f32`, which is IEEE 754
  binary32 (§ 14.4.4), `>>` on `u32` is the logical shift and `&` the bitwise and (§ 8.10), and
  `f32(e)` of a `u32` is the model's conversion (§ 17.1.2.4, § 15.7.6), which on the integers
  below `256` is exact (`Binary32.ofU32_exact_of_lt`). Under the Finite Math
  Assumption (§ 15.7.2) an infinity or a NaN may be an indeterminate value, so its field is not
  fixed: hence no value there. A subnormal may be flushed to zero and the sign of a zero may be
  ignored (§ 15.7.2), which leaves the field `0` either way. That `x` holds the model's value or
  its flush to zero is assumed. The node's value is defined as the IR's, so
  `Ir.FExpr.toWgsl_evalF32` holds on it by definition; that the printed text computes that value
  is this assumption, not a theorem. Not tested on a GPU here;
* `+`, `-`, `*` and `/` are given a value only when one of their operands reads a variable,
  that is, when the expression is not a const-expression (§ 8.1.1), as for `u32`. A
  const-expression is evaluated before the shader runs; with only literals as operands it
  is evaluated in `AbstractFloat` (binary64, § 6.2.1) and converted afterwards, and an
  overflow is a shader-creation error (§ 15.7.2);
* a decimal literal `m / 10 ^ e`, printed without a suffix (as in `1000.0`), is an
  `AbstractFloat` that is converted to `f32` where it meets an `f32` operand. It denotes
  `ops.ofDecimal m e` and is given a value only when `Binary32.literalOk m e`: at most 20
  digits in `m` and at most the largest finite `f32`;
* `(e)` denotes `e`, and reading an `f32` variable reads the innermost `f32` binding with
  that name;
* `let x: f32 = e;` evaluates `e` once and binds `x`, which cannot
  be assigned, to its value; the later declarations and the `return` read that value. An
  identifier that resolves to a `let` declaration is not a const-expression (§ 8.1.1), so an
  operation with such an operand is evaluated at run time. The declarations come after the
  `u32` statements, so their initializers read the `u32` variables as the statements leave
  them. The semantics keeps `u32` and `f32` variables apart; in WGSL they share one scope,
  where a second declaration of a name, or one of the name of a parameter, is rejected
  (naga 30.0.2 reports a redefinition), which the semantics does not model (lowerings avoid
  it);
* `select(f, t, a < b)` with `f32` operands is `t` if `ops.lt a b` and `f` otherwise (§ 17.3.3
  select, § 8.9 Comparison Expressions: `<` on `f32` compares the values). All four operands are
  evaluated, as for `u32`. The comparison is given a value only when one of its operands reads
  a variable, so that it is not a const-expression, which would compare `AbstractFloat`
  (binary64) values before the shader runs; the `select` then has an argument that is not a
  const-expression, so its literal arguments are converted to `f32` (§ 6.1.3 Overload
  Resolution eliminates a candidate with an abstract type when another argument is not a
  const-expression). `==` is not given an `f32` value;
* the `u32` constructs (`^`, `<<`, `>>`, `%` and `u32` literals) are not given an `f32` value.

The semantics is an idealization of WGSL: WGSL allows an implementation results that are
not `ops` of the operands for any single `ops`. With `ops = Binary32.rne` (IEEE 754 binary32,
round-to-nearest-even), it differs from what the WGSL specification (the version cited
above) guarantees in these ways:

* rounding (§ 15.7.2, § 15.7.4): no rounding mode is specified. A correctly rounded
  operation (`+`, `-`, `*`, conversion from `u32`; § 15.7.4.1, § 15.7.6) may round the
  exact result up or down, and different instances of one conversion may choose
  differently. Round-to-nearest-even is one of the allowed results; a result that is
  exact (`Binary32.addExact` and its siblings) is the only allowed one, apart from the
  flushing of subnormals and the sign of zero below (`Binary32.mulWith_eq_of_exact` and its
  siblings, for every rounding function that keeps representable values);
* division (§ 15.7.4.1): `x / y` is accurate to 2.5 ULP for `|y|` in `[2^-126, 2^126]`, and
  its accuracy is undefined outside that range. It need not be correctly rounded, even
  when the exact quotient is representable;
* square root (§ 15.7.4.1, § 17.5.58): `sqrt(x)` inherits its accuracy from
  `1.0 / inverseSqrt(x)`, where `inverseSqrt` is accurate to 2 ULP and the division to 2.5 ULP;
  it need not be correctly rounded, even when `x` is an exact square. Its domain is
  `[0, +∞]`; at `x = 0` the inherited expression divides by an infinite `inverseSqrt(0)`, an
  infinity that the Finite Math Assumption lets an implementation assume away, so the
  result at `±0` (and at subnormal inputs, which may be flushed to zero) is not pinned
  down by the accuracy table;
* subnormals (§ 15.7.2): any input or output of these operations may be flushed to zero;
* signed zeros (§ 15.7.2): an implementation may ignore the sign of a zero;
* overflow, infinities and NaN (§ 15.7.2 Finite Math Assumption, § 15.7.3): at run time an
  implementation may assume none occurs; a result that overflows, or is an infinity or a
  NaN, is then an indeterminate value. Where a NaN result is not excluded this way, it is
  assumed to be any NaN, with sign and payload unspecified, as for Rust (`Evidentc.Binary32`,
  section NaN results): the specification fixes no NaN bit pattern. An overflow between the
  largest finite value and `2^128` may round to either;
* comparison and `select`: `a < b` and `select` round nothing, so on finite operands they
  give the model's value apart from the flushing of subnormals and the sign of zero: a
  subnormal operand may be flushed to zero, which can change a comparison (`-1e-45 < 0` is
  true, and false once `-1e-45` is flushed), and the sign of a zero may be ignored. Where an
  operand of `<` is a NaN or an infinity, the operand may be an indeterminate value under the
  Finite Math Assumption (§ 15.7.2), and so may the comparison. `select` evaluates both of its
  values (it is a function call), and an overflow or a NaN in either value, chosen or not, lets
  the implementation treat the result as an indeterminate value, so a `select` does not guard
  against an unchosen value that overflows or is a NaN; code that relies on choosing away such a
  value is outside what the semantics describes on WGSL.
  WGSL's built-in `min`, `max` and `clamp` are not used. § 17.5.42 and § 17.5.41 define
  `min(e1, e2)` as `e2` if `e2 < e1` and `e1` otherwise, and `max(e1, e2)` as `e2` if `e1 < e2`
  and `e1` otherwise, but either may return either value when both are subnormal, and the note of
  § 15.7.2 warns that they "may not return the expected result due to optimizations about the
  presence of NaNs and infinities"; § 17.5.10 lets `clamp(e, low, high)` on floating-point
  types be either `min(max(e, low), high)` or the median of the three values, which differ when
  `low > high`. The IR's `min`, `max` and `clamp` (`Evidentc.Ir.FExpr.min`) are printed as the
  `select` on `<` that defines them;
* reassociation and fusion (§ 15.7.5): an implementation may reorder operations, as in
  `(a * b) / c` to `(a / c) * b`, and may fuse operations (such as `a * b + c` into one
  fused multiply-add) when the result is at least as accurate. The semantics evaluates the
  tree as written, rounding after every operation;
* truncation, conversion to `u32` and bit cast: `trunc` is correctly rounded (§ 15.7.4.1),
  and an integer part is an `f32` value, so it is exact, apart from the flushing of subnormals
  and the sign of zero above. `floor` is correctly rounded too (§ 15.7.4.1), and its result is an
  integer, so it is exact in the same way; the sign of a zero result, as in `floor(-0.0)`, may be
  ignored, which the specification does not single out. `fract`, which this subset prints as
  `e - floor(e)`, has its accuracy inherited from that expression (§ 15.7.4.1), so the `-` may round
  up or down where the difference is not an `f32` value (a negative `e` near zero), and § 17.5.33
  states its valid results as the closed interval `[0, 1.0]`. The section numbers and the wording of
  § 15.7.4.1, § 17.5.31 and § 17.5.33 were read from the editor's draft of the specification
  (gpuweb/gpuweb `wgsl/index.bs`, 2026-12-05) through a summarizing tool, not verbatim, with the
  numbers checked against the table of contents of the version cited above. The conversion
  `u32(x)` rounds toward zero; a NaN gives an
  indeterminate value, and a value out of range is clamped to `[0, 4294967040]`
  (§ 15.7.6), which Rust's `x as u32` does not do from `2^32` up (it gives `4294967295`).
  `bitcast<f32>` reinterprets the bits, but its result may be flushed to zero when it is
  subnormal (§ 15.7.2), and an infinity or a NaN may be an indeterminate value. With
  `ops = Binary32.rne`, `ops.toU32` and `ops.ofBits` have no value on these inputs
  (`Binary32.toU32`, `Binary32.ofBits`), so the semantics gives a value only where WGSL's
  result is the model's;
* literals (§ 3.5.2, § 15.7.6): a literal's decimal value is converted to `AbstractFloat`
  and then to `f32`, each step rounding up or down, so a literal whose value is not an
  `f32` value may round to either neighbour; one that is an `f32` value
  (`Binary32.ofDecimalExact`) is that value.

A generator records this as an assumed claim with its scope. Read against the text of the
specification (not proven): for each single operation of a function accepted by this
semantics, the `Binary32.rne` result is one of the results that WGSL allows, because it is
a correctly rounded result, within any ULP bound, and an indeterminate value may be any
value; but WGSL also allows the others listed above, and reassociation or fusion may
change the result of a whole expression.

Types are not checked beyond this: the semantics does not model a WGSL type checker or the
uniformity analysis (see Uniformity above), and the resource rules of WGSL do not arise in
this subset. Whether
printed text parses and validates is not proven here; a generator that uses this AST
checks it by running a WGSL validator (such as naga) on its output.

## Printer

`FnDef.print`, `U32FnDef.print`, `F32FnDef.print`, `ArrayFnDef.print` and `InPlaceFnDef.print` turn the AST into WGSL source through the templates below, filled by
`Evidentc.Template.fill`. The printer is not proven to produce text that parses to the
same AST.

This module depends on Lean core only.
-/

namespace Evidentc.Wgsl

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
  /-- `+`, on `u32` and on `f32`. -/
  | add
  /-- `-`, on `u32` (modulo `2^32`) and on `f32`. -/
  | sub
  /-- `*`, on `u32` and on `f32`. -/
  | mul
  /-- `/`, on `u32` (by a non-zero divisor, and not as a const-expression, see `canOverflow`)
  and on `f32`. -/
  | div
  /-- `%`, given a value on `u32` only. -/
  | rem
  deriving Repr, DecidableEq

/-- A comparison operator on `u32`, which gives a `bool`. -/
inductive CmpOp where
  /-- `==` -/
  | eq
  /-- `<` -/
  | lt
  deriving Repr, DecidableEq

inductive Expr where
  | var (name : String)
  /-- A `u32` literal, printed with the suffix `u`, as in `13u`. -/
  | lit (n : Nat)
  /-- An `f32` decimal literal: digits `m` with `e` digits after the decimal point, which
  denotes `m / 10 ^ e`. Printed without a suffix, as in `1000.0` (`m = 10000`, `e = 1`);
  with `e = 0` it is printed with a trailing point, as in `5.`. -/
  | f32Lit (m e : Nat)
  /-- `(e)`. -/
  | paren (e : Expr)
  | bin (op : BinOp) (lhs rhs : Expr)
  /-- `-e`, the negation of an `f32` value (§ 8.8). -/
  | neg (e : Expr)
  /-- `f32(e)`, the conversion of a `u32` value. -/
  | f32Of (e : Expr)
  /-- `sqrt(e)`, the built-in function (§ 17.5.58) on `f32`. -/
  | sqrt (e : Expr)
  /-- `trunc(e)`, the built-in function (§ 17.5.63) on `f32`. -/
  | trunc (e : Expr)
  /-- `floor(e)`, the built-in function (§ 17.5.31) on `f32`. -/
  | floor (e : Expr)
  /-- `u32(e)`, the conversion of an `f32` value (§ 17.1.2.16). -/
  | u32Of (e : Expr)
  /-- `bitcast<f32>(e)`, the `f32` value with the bits of the `u32` value `e` (§ 17.2.1). -/
  | bitcastF32 (e : Expr)
  /-- `f32((bitcast<u32>(x) >> 23u) & 255u)`: the biased exponent field of the `f32` variable `x`,
  converted to `f32`. -/
  | exponentField (x : String)
  /-- `select(f, t, a op b)`: `t` if `a op b`, otherwise `f`. -/
  | select (op : CmpOp) (a b t f : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  /-- `var name = init;` -/
  | varDecl (name : String) (init : Expr)
  /-- `let name = init;`, a value that cannot be assigned. -/
  | letDecl (name : String) (init : Expr)
  /-- `name = rhs;` -/
  | assign (name : String) (rhs : Expr)
  /-- `for (var var = 0u; var < countu; var++) { body }` -/
  | forRange (var : String) (count : Nat) (body : List Stmt)
  deriving Repr

/- `deriving DecidableEq` does not handle the nested occurrence `List Stmt` in Lean v4.19.0,
so the instance is written out, by structural recursion. -/
mutual
/-- Decidable equality of statements. -/
def Stmt.decEq : (a b : Stmt) → Decidable (a = b)
  | .varDecl n e, .varDecl n' e' =>
    if h : n = n' ∧ e = e' then isTrue (by rw [h.1, h.2])
    else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
  | .letDecl n e, .letDecl n' e' =>
    if h : n = n' ∧ e = e' then isTrue (by rw [h.1, h.2])
    else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
  | .assign n e, .assign n' e' =>
    if h : n = n' ∧ e = e' then isTrue (by rw [h.1, h.2])
    else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
  | .forRange i n b, .forRange i' n' b' =>
    match Stmt.decEqList b b' with
    | isTrue hb =>
      if h : i = i' ∧ n = n' then isTrue (by rw [h.1, h.2, hb])
      else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
    | isFalse hb => isFalse (by intro h'; cases h'; exact hb rfl)
  | .varDecl .., .letDecl .. | .varDecl .., .assign .. | .varDecl .., .forRange ..
  | .letDecl .., .varDecl .. | .letDecl .., .assign .. | .letDecl .., .forRange ..
  | .assign .., .varDecl .. | .assign .., .letDecl .. | .assign .., .forRange ..
  | .forRange .., .varDecl .. | .forRange .., .letDecl .. | .forRange .., .assign .. =>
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

/-- `fn name(param: paramTy) -> retTy { body; return result; }`; the body may be empty. -/
structure FnDef where
  name : String
  param : String
  paramTy : Ty
  retTy : Ty
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

/-- `fn name(p1: u32, p2: u32, ...) -> u32 { body; return result; }`: every parameter and
the result have type `u32`; the body may be empty. -/
structure U32FnDef where
  name : String
  params : List String
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

/-- `fn name(p1: T1, p2: T2, ...) -> f32 { body; lets; return result; }`: parameters of type
`u32` or `f32`, `u32` statements, `f32` declarations `let x: f32 = e;` (`lets`, as pairs
`(x, e)`), and an `f32` result; the body and the declarations may be empty. -/
structure F32FnDef where
  name : String
  params : List (String × Ty)
  body : List Stmt
  lets : List (String × Expr)
  result : Expr
  deriving Repr, DecidableEq

/-- `fn name(p1: u32, p2: u32, ...) -> array<u32, N> { body; return array<u32, N>(r1, ...,
rN); }`, with `N` the number of results; the body may be empty. -/
structure ArrayFnDef where
  name : String
  params : List String
  body : List Stmt
  results : List Expr
  deriving Repr, DecidableEq

/-- `fn name(state: ptr<function, array<u32, N>>) { let l1 = (*state)[0u]; ...;
let lN = (*state)[(N - 1)u]; body; *state = array<u32, N>(r1, ..., rN); }`, with `N` the
number of results: the words of the array are bound to the names `loads`, in order, and the
results are stored back into the array; the body may be empty. -/
structure InPlaceFnDef where
  name : String
  state : String
  loads : List String
  body : List Stmt
  results : List Expr
  deriving Repr, DecidableEq

/-! ## Semantics of the `u32` subset -/

/-- A binding: name, whether it is a `var` (assignable), and its value. The head is
innermost. -/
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
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .rem, a, b => if b = 0 then none else some (a % b)
  | .div, a, b => if b = 0 then none else some (a / b)

def CmpOp.apply : CmpOp → BitVec 32 → BitVec 32 → Bool
  | .eq, a, b => a == b
  | .lt, a, b => a.ult b

/-- `+`, `-`, `*` and `/`, which can overflow (`+`, `-` and `*` on `u32`, all four on `f32`). -/
def BinOp.canOverflow : BinOp → Bool
  | .add | .sub | .mul | .div => true
  | _ => false

/-- The expression reads a variable, so it is not a const-expression. -/
def Expr.hasVar : Expr → Bool
  | .var _ | .exponentField _ => true
  | .lit _ | .f32Lit _ _ => false
  | .paren a => a.hasVar
  | .bin _ a b => a.hasVar || b.hasVar
  | .neg a | .f32Of a | .sqrt a | .trunc a | .floor a | .u32Of a | .bitcastF32 a => a.hasVar
  | .select _ a b t f => a.hasVar || b.hasVar || t.hasVar || f.hasVar

/-- No `+`, `-`, `*`, `/`, `sqrt`, `trunc` or `floor` in the expression is a const-expression: each has an
operand that reads a variable. A `u32` overflow can then only happen at run time, where it wraps, and an `f32`
operation is evaluated in `f32` at run time, not in `AbstractFloat` before the shader runs. A
negation `-e` may be a const-expression: it is exact and cannot overflow in `AbstractFloat`. -/
def Expr.noConstArith : Expr → Bool
  | .var _ | .lit _ | .f32Lit _ _ | .exponentField _ => true
  | .paren a => a.noConstArith
  | .bin op a b => (!op.canOverflow || a.hasVar || b.hasVar) && a.noConstArith && b.noConstArith
  | .neg a | .f32Of a => a.noConstArith
  | .sqrt a | .trunc a | .floor a => a.hasVar && a.noConstArith
  | .u32Of a | .bitcastF32 a => a.noConstArith
  | .select _ a b t f => a.noConstArith && b.noConstArith && t.noConstArith && f.noConstArith

mutual
/-- No `+`, `-`, `*`, `/`, `sqrt`, `trunc` or `floor` in the statement is a const-expression
(`Expr.noConstArith`); for a loop, in its body (its condition `i < Nu` and update `i++` read the variable `i`). -/
def Stmt.noConstArith : Stmt → Bool
  | .varDecl _ e | .letDecl _ e | .assign _ e => e.noConstArith
  | .forRange _ _ body => stmtsNoConstArith body

/-- `Stmt.noConstArith` of every statement. -/
def stmtsNoConstArith : List Stmt → Bool
  | [] => true
  | s :: ss => s.noConstArith && stmtsNoConstArith ss
end

/-- No `+`, `-`, `*` or `/` in the function is a const-expression (`Expr.noConstArith`). -/
def U32FnDef.noConstArith (f : U32FnDef) : Bool :=
  stmtsNoConstArith f.body && f.result.noConstArith

/-- No `+`, `-`, `*` or `/` in the function is a const-expression (`Expr.noConstArith`): in
the statements, the declarations and the result. -/
def F32FnDef.noConstArith (f : F32FnDef) : Bool :=
  stmtsNoConstArith f.body && f.lets.all (·.2.noConstArith) && f.result.noConstArith

mutual
/-- The names that the statement declares: with `var` or `let`, or as the counter of a `for`
loop and in its body. -/
def Stmt.declNames : Stmt → List String
  | .varDecl n _ | .letDecl n _ => [n]
  | .assign _ _ => []
  | .forRange i _ body => i :: declNames body

/-- The names that the statements declare with `var` or `let`, in order, including the counters of
loops and the names in their bodies. -/
def declNames : List Stmt → List String
  | [] => []
  | .varDecl n _ :: ss | .letDecl n _ :: ss => n :: declNames ss
  | .assign _ _ :: ss => declNames ss
  | .forRange i c body :: ss => (Stmt.forRange i c body).declNames ++ declNames ss
end

def Expr.eval (env : Env) : Expr → Option (BitVec 32)
  | .var n => (env.lookup n).map (·.2)
  | .lit n => if n < 2 ^ 32 then some (BitVec.ofNat 32 n) else none
  | .f32Lit _ _ => none
  | .paren a => a.eval env
  | .bin op a b =>
    if op.canOverflow && !a.hasVar && !b.hasVar then none
    else do op.apply (← a.eval env) (← b.eval env)
  | .neg _ | .f32Of _ | .sqrt _ | .trunc _ | .floor _ | .u32Of _ | .bitcastF32 _ | .exponentField _ =>
    none
  | .select op a b t f => do
    let x ← a.eval env
    let y ← b.eval env
    let vt ← t.eval env
    let vf ← f.eval env
    pure (if op.apply x y then vt else vf)

mutual
def Stmt.exec (env : Env) : Stmt → Option Env
  | .varDecl n e => do pure ((n, true, ← e.eval env) :: env)
  | .letDecl n e => do pure ((n, false, ← e.eval env) :: env)
  | .assign n rhs => do
    let (mu, _) ← env.lookup n
    if mu then
      let w ← rhs.eval env
      pure (env.set n w)
    else none
  | .forRange i n body =>
    if n < 2 ^ 32 ∧ i ∉ declNames body then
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

/-- The environment at the start of the body: each parameter bound, not assignable, to its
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

/-- The words `f(args)` returns; `none` if the parameter names are not distinct, the number
of arguments is not the number of parameters, there is no result, or a name that the body
declares is declared twice or is a parameter. -/
def ArrayFnDef.eval (f : ArrayFnDef) (args : List (BitVec 32)) : Option (List (BitVec 32)) :=
  if f.params.Nodup ∧ args.length = f.params.length ∧ f.results ≠ [] ∧
      (declNames f.body).Nodup ∧ (∀ n ∈ declNames f.body, n ∉ f.params) then do
    let env ← execStmts (paramEnv f.params args) f.body
    f.results.mapM (·.eval env)
  else none

/-- The words that `f(&a)` leaves in the array `a`, whose words are `s` in order; `none` if
the bound names are not distinct, if `s`, the bindings and the stored elements do not have
the same, nonzero, number of words, if the name of the pointer is a bound name or is
declared in the body, or if a name that the body declares is declared twice or is a bound
name. -/
def InPlaceFnDef.run (f : InPlaceFnDef) (s : List (BitVec 32)) : Option (List (BitVec 32)) :=
  if f.loads.Nodup ∧ s.length = f.loads.length ∧ f.results.length = f.loads.length ∧
      f.loads ≠ [] ∧ f.state ∉ f.loads ∧ f.state ∉ declNames f.body ∧
      (declNames f.body).Nodup ∧ (∀ n ∈ declNames f.body, n ∉ f.loads) then do
    let env ← execStmts (paramEnv f.loads s) f.body
    f.results.mapM (·.eval env)
  else none

/-- No `+`, `-`, `*` or `/` in the function is a const-expression (`Expr.noConstArith`). -/
def ArrayFnDef.noConstArith (f : ArrayFnDef) : Bool :=
  stmtsNoConstArith f.body && f.results.all (·.noConstArith)

/-- No `+`, `-`, `*` or `/` in the function is a const-expression (`Expr.noConstArith`). -/
def InPlaceFnDef.noConstArith (f : InPlaceFnDef) : Bool :=
  stmtsNoConstArith f.body && f.results.all (·.noConstArith)

/-! ## Semantics of the `f32` subset -/

section F32

variable {F : Type} (ops : Binary32Ops F)

/-- The `u32` value of a word in an `f32` expression: `u32(x)` for an `f32` variable `x` is
`ops.toU32` of its value, and `a << b` shifts the word `a` by the `u32` value of `b`. Nothing
else is a word. -/
def Expr.evalWord (env : Env) (fenv : List (String × F)) : Expr → Option (BitVec 32)
  | .u32Of (.var x) => do ops.toU32 (← fenv.lookup x)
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
  | .bin op a b =>
    if !a.hasVar && !b.hasVar then none
    else match op with
      | .add => do pure (ops.add (← a.evalF32 env fenv) (← b.evalF32 env fenv))
      | .sub => do pure (ops.sub (← a.evalF32 env fenv) (← b.evalF32 env fenv))
      | .mul => do pure (ops.mul (← a.evalF32 env fenv) (← b.evalF32 env fenv))
      | .div => do pure (ops.div (← a.evalF32 env fenv) (← b.evalF32 env fenv))
      | _ => none
  | .neg a => do pure (ops.neg (← a.evalF32 env fenv))
  | .f32Of a => do pure (ops.ofU32 (← a.eval env))
  | .sqrt a => if a.hasVar then do pure (ops.sqrt (← a.evalF32 env fenv)) else none
  | .trunc a => if a.hasVar then do pure (ops.trunc (← a.evalF32 env fenv)) else none
  | .floor a => if a.hasVar then do pure (ops.floor (← a.evalF32 env fenv)) else none
  | .u32Of _ => none
  | .bitcastF32 a => do ops.ofBits (← a.evalWord ops env fenv)
  | .exponentField x => do pure (ops.ofU32 (← ops.exponentField (← fenv.lookup x)))
  | .select .lt a b t f =>
    if a.hasVar || b.hasVar then do
      let x ← a.evalF32 env fenv
      let y ← b.evalF32 env fenv
      let vt ← t.evalF32 env fenv
      let vf ← f.evalF32 env fenv
      pure (if ops.lt x y then vt else vf)
    else none
  | .select .eq _ _ _ _ => none

/-- The environments at the start of the body: each `u32` parameter bound, not assignable,
to its argument (`.inl`), and each `f32` parameter to its argument (`.inr`). An argument of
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

/-- Run the declarations `let x: f32 = e;`: each initializer is evaluated once, and its value
is bound in front of `fenv`. -/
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
together with `BinOp.token`, `Ty.token`, `Ty.literalSuffix`, the digits of literals
(`Evidentc.decimalParts` for `f32` literals) and the line break after each statement line,
they are all the text the printer adds. -/
def fnTemplate : String :=
  "fn $fn_name($param_name: $param_type) -> $return_type {\n$body$return\n}"
def stmtLineTemplate : String := "    $stmt"
def varDeclTemplate : String := "var $name = $init;"
def letDeclTemplate : String := "let $name = $init;"
def letTemplate : String := "let $name: $type = $init;"
def assignTemplate : String := "$name = $rhs;"
def returnTemplate : String := "return $expr;"
def u32FnTemplate : String := "fn $fn_name($params) -> $return_type {\n$body$return\n}"
def paramTemplate : String := "$param_name: $param_type"
def paramSeparator : String := ", "
def binTemplate : String := "$lhs $op $rhs"
def parenTemplate : String := "($expr)"
def negTemplate : String := "-$expr"
def litTemplate : String := "$digits$suffix"
def f32LitTemplate : String := "$int.$frac"
def f32OfTemplate : String := "f32($expr)"
def sqrtTemplate : String := "sqrt($expr)"
def truncTemplate : String := "trunc($expr)"
def floorTemplate : String := "floor($expr)"
def u32OfTemplate : String := "u32($expr)"
def bitcastF32Template : String := "bitcast<f32>($expr)"
def exponentFieldTemplate : String := "f32((bitcast<u32>($var) >> $shift) & $mask)"
def arrayTypeTemplate : String := "array<$elem_type, $len>"
def arrayTemplate : String := "$array_type($elems)"
def elemSeparator : String := ", "
def inPlaceFnTemplate : String :=
  "fn $fn_name($state: ptr<$address_space, $state_type>) {\n$body$store\n}"
def addressSpace : String := "function"
def loadTemplate : String := "let $name = (*$state)[$index];"
def storeTemplate : String := "*$state = $value;"
def selectTemplate : String := "select($if_false, $if_true, $lhs $op $rhs)"
def forTemplate : String := "for (var $var = $start; $var < $count; $var++) {"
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

def Ty.token : Ty → String
  | .u32 => "u32"
  | .f32 => "f32"

/-- The suffix of a literal of this type. The printer uses it for `u32` literals only:
`f32` literals (`Expr.f32Lit`) are printed without a suffix. -/
def Ty.literalSuffix : Ty → String
  | .u32 => "u"
  | .f32 => "f"

def allBinOps : List BinOp := [.xor, .and, .or, .shl, .shr, .add, .sub, .mul, .div, .rem]
example : ∀ o : BinOp, o ∈ allBinOps := by intro o; cases o <;> decide
def allCmpOps : List CmpOp := [.eq, .lt]
example : ∀ o : CmpOp, o ∈ allCmpOps := by intro o; cases o <;> decide
def allTys : List Ty := [.u32, .f32]
example : ∀ t : Ty, t ∈ allTys := by intro t; cases t <;> decide

/-- An operand of a binary operator or of a comparison: compound operands (binary
operations) are parenthesized. A `select` is a call expression, which needs none. The operand of
`-` is parenthesized when it is a binary operation or a negation: `--` is a token of WGSL
(§ 16.3, the decrement), so `--x` would not parse as a double negation. -/
def Expr.print : Expr → String
  | .var n => n
  | .lit n => fill litTemplate [("digits", toString n), ("suffix", Ty.u32.literalSuffix)]
  | .f32Lit m e =>
    let (i, f) := decimalParts m e
    fill f32LitTemplate [("int", i), ("frac", f)]
  | .paren a => fill parenTemplate [("expr", a.print)]
  | .bin op a b =>
    let operand (e : Expr) (s : String) : String :=
      match e with
      | .bin .. => fill parenTemplate [("expr", s)]
      | _ => s
    fill binTemplate [("lhs", operand a a.print), ("op", op.token), ("rhs", operand b b.print)]
  | .neg a =>
    let operand := match a with
      | .bin .. | .neg .. => fill parenTemplate [("expr", a.print)]
      | _ => a.print
    fill negTemplate [("expr", operand)]
  | .f32Of a => fill f32OfTemplate [("expr", a.print)]
  | .sqrt a => fill sqrtTemplate [("expr", a.print)]
  | .trunc a => fill truncTemplate [("expr", a.print)]
  | .floor a => fill floorTemplate [("expr", a.print)]
  | .u32Of a => fill u32OfTemplate [("expr", a.print)]
  | .bitcastF32 a => fill bitcastF32Template [("expr", a.print)]
  | .exponentField x =>
    let lit (n : Nat) := fill litTemplate [("digits", toString n), ("suffix", Ty.u32.literalSuffix)]
    fill exponentFieldTemplate [("var", x), ("shift", lit 23), ("mask", lit 255)]
  | .select op a b t f =>
    let operand (e : Expr) (s : String) : String :=
      match e with
      | .bin .. => fill parenTemplate [("expr", s)]
      | _ => s
    fill selectTemplate [("if_false", f.print), ("if_true", t.print), ("lhs", operand a a.print),
      ("op", op.token), ("rhs", operand b b.print)]

mutual
/-- The lines of a statement, without the indentation of the block it is in: one line, or for
a loop its header, the lines of its body each indented by `stmtLineTemplate`, and `}`. -/
def Stmt.lines : Stmt → List String
  | .varDecl n e => [fill varDeclTemplate [("name", n), ("init", e.print)]]
  | .letDecl n e => [fill letDeclTemplate [("name", n), ("init", e.print)]]
  | .assign n rhs => [fill assignTemplate [("name", n), ("rhs", rhs.print)]]
  | .forRange i n body =>
    fill forTemplate [("var", i), ("start", (Expr.lit 0).print), ("count", (Expr.lit n).print)] ::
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
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)]
  fill fnTemplate [("fn_name", f.name), ("param_name", f.param), ("param_type", f.paramTy.token),
    ("return_type", f.retTy.token),
    ("body", bodyText f.body),
    ("return", line (fill returnTemplate [("expr", f.result.print)]))]

def U32FnDef.print (f : U32FnDef) : String :=
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)]
  let params := f.params.map fun p =>
    fill paramTemplate [("param_name", p), ("param_type", Ty.u32.token)]
  fill u32FnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("return_type", Ty.u32.token),
    ("body", bodyText f.body),
    ("return", line (fill returnTemplate [("expr", f.result.print)]))]

def F32FnDef.print (f : F32FnDef) : String :=
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)]
  let params := f.params.map fun (p, t) =>
    fill paramTemplate [("param_name", p), ("param_type", t.token)]
  let lets := f.lets.map fun (n, e) =>
    fill letTemplate [("name", n), ("type", Ty.f32.token), ("init", e.print)]
  fill u32FnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("return_type", Ty.f32.token),
    ("body", bodyText f.body ++
      String.join (lets.map fun l => line l ++ "\n")),
    ("return", line (fill returnTemplate [("expr", f.result.print)]))]

/-- `array<u32, n>`. -/
def arrayType (n : Nat) : String :=
  fill arrayTypeTemplate [("elem_type", Ty.u32.token), ("len", toString n)]

/-- `array<u32, N>(e1, ..., eN)`. -/
def arrayPrint (es : List Expr) : String :=
  fill arrayTemplate [("array_type", arrayType es.length),
    ("elems", elemSeparator.intercalate (es.map (·.print)))]

def ArrayFnDef.print (f : ArrayFnDef) : String :=
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)]
  let params := f.params.map fun p =>
    fill paramTemplate [("param_name", p), ("param_type", Ty.u32.token)]
  fill u32FnTemplate [("fn_name", f.name), ("params", paramSeparator.intercalate params),
    ("return_type", arrayType f.results.length),
    ("body", bodyText f.body),
    ("return", line (fill returnTemplate [("expr", arrayPrint f.results)]))]

def InPlaceFnDef.print (f : InPlaceFnDef) : String :=
  let line (s : String) : String := fill stmtLineTemplate [("stmt", s)]
  let loads := (f.loads.zip (List.range f.loads.length)).map fun (n, i) =>
    fill loadTemplate [("name", n), ("state", f.state), ("index", (Expr.lit i).print)]
  fill inPlaceFnTemplate [("fn_name", f.name), ("state", f.state),
    ("address_space", addressSpace), ("state_type", arrayType f.results.length),
    ("body", String.join (loads.map (line · ++ "\n")) ++
      bodyText f.body),
    ("store", line (fill storeTemplate [("state", f.state), ("value", arrayPrint f.results)]))]

#guard (Expr.bin .xor (.var "x") (.bin .shl (.var "x") (.lit 3))).print = "x ^ (x << 3u)"
#guard (Stmt.assign "x" (.bin .xor (.var "x") (.bin .shr (.var "x") (.lit 17)))).print =
  "x = x ^ (x >> 17u);"
#guard (Expr.bin .div (.paren (.f32Lit 124062 8)) (.paren (.var "x"))).print = "(0.00124062) / (x)"
#guard (FnDef.mk "f" "x" .f32 .f32 [] (.bin .mul (.var "x") (.f32Lit 10000 1))).print =
  "fn f(x: f32) -> f32 {\n    return x * 1000.0;\n}"
#guard (FnDef.mk "f" "x" .u32 .u32 [.varDecl "y" (.var "x")] (.var "y")).print =
  "fn f(x: u32) -> u32 {\n    var y = x;\n    return y;\n}"
#guard (U32FnDef.mk "f" ["a", "b"] [.varDecl "y" (.var "a"), .assign "y" (.var "b")] (.var "y")).print =
  "fn f(a: u32, b: u32) -> u32 {\n    var y = a;\n    y = b;\n    return y;\n}"
#guard (U32FnDef.mk "f" ["a", "b"] [.varDecl "y" (.var "a"), .assign "y" (.var "b")] (.var "y")).eval
  [1, 2] = some 2
#guard (U32FnDef.mk "f" ["a", "a"] [] (.var "a")).eval [1, 2] = none
-- `let` declares a value: reading it is reading the value, assigning it has no value.
#guard (U32FnDef.mk "f" ["a", "b"] [.letDecl "y" (.bin .xor (.var "a") (.var "b"))] (.var "y")).print =
  "fn f(a: u32, b: u32) -> u32 {\n    let y = a ^ b;\n    return y;\n}"
#guard (U32FnDef.mk "f" ["a", "b"] [.letDecl "y" (.bin .xor (.var "a") (.var "b"))] (.var "y")).eval
  [1, 3] = some 2
#guard (U32FnDef.mk "f" ["a", "b"] [.letDecl "y" (.var "a"), .assign "y" (.var "b")] (.var "y")).eval
  [1, 2] = none
#guard (U32FnDef.mk "f" ["a"] [.forRange "i" 2 [.letDecl "i" (.var "a")]] (.var "a")).eval [1] = none
#guard (Expr.bin .add (.bin .mul (.var "x") (.lit 5)) (.var "y")).print = "(x * 5u) + y"
#guard (U32FnDef.mk "f" ["a"] [] (.bin .add (.var "a") (.lit 1))).eval [0xFFFFFFFF] = some 0
#guard (U32FnDef.mk "f" ["a"] [] (.bin .mul (.lit 65536) (.var "a"))).eval [65537] = some 65536
-- `+` and `*` of two const-expressions are not given a value.
#guard (U32FnDef.mk "f" ["a"] [] (.bin .add (.lit 1) (.lit 2))).eval [0] = none
#guard (U32FnDef.mk "f" ["a"] [] (.bin .mul (.var "a") (.paren (.bin .mul (.lit 2) (.lit 3))))).eval [1] = none
#guard (U32FnDef.mk "f" ["a"] [] (.bin .xor (.lit 1) (.lit 2))).eval [0] = some 3
#guard (U32FnDef.mk "f" ["a"] [] (.bin .add (.lit 1) (.lit 2))).noConstArith = false
#guard (U32FnDef.mk "f" ["a"] [.varDecl "y" (.bin .mul (.lit 2) (.lit 3))] (.var "a")).noConstArith = false
#guard (U32FnDef.mk "f" ["a"] [] (.bin .mul (.lit 3) (.bin .add (.var "a") (.lit 1)))).noConstArith = true
#guard (U32FnDef.mk "f" ["a", "b"] [.assign "a" (.var "b")] (.var "a")).eval [1, 2] = none

#guard (F32FnDef.mk "f" [("x", .u32), ("y", .f32)] [.varDecl "z" (.var "x")] []
  (.bin .add (.f32Of (.bin .shr (.var "z") (.lit 8))) (.paren (.var "y")))).print =
  "fn f(x: u32, y: f32) -> f32 {\n    var z = x;\n    return f32(z >> 8u) + (y);\n}"
#guard (F32FnDef.mk "f" [("x", .u32), ("y", .f32)] [] []
  (.bin .add (.sqrt (.f32Of (.var "x"))) (.sqrt (.bin .mul (.var "y") (.var "y"))))).print =
  "fn f(x: u32, y: f32) -> f32 {\n    return sqrt(f32(x)) + sqrt(y * y);\n}"
#guard (F32FnDef.mk "f" [("y", .f32)] [] [] (.sqrt (.var "y"))).evalF32 Binary32.rne [.inr 0x40800000] =
  some 0x40000000
#guard (F32FnDef.mk "f" [("y", .f32)] [] [] (.sqrt (.f32Lit 4 0))).evalF32 Binary32.rne [.inr 0] = none
#guard (F32FnDef.mk "f" [("t", .f32)] [] []
  (.bin .mul (.trunc (.var "t")) (.bitcastF32 (.bin .shl (.u32Of (.var "t")) (.lit 23))))).print =
  "fn f(t: f32) -> f32 {\n    return trunc(t) * bitcast<f32>(u32(t) << 23u);\n}"
#guard (F32FnDef.mk "f" [("t", .f32)] [] []
  (.bin .mul (.trunc (.var "t")) (.bitcastF32 (.bin .shl (.u32Of (.var "t")) (.lit 23))))).evalF32
  Binary32.rne [.inr 0x43008000] = some 0x43800000
-- The exponent field: a call, which needs no parentheses; `3.0` gives `128`, `+∞` no value.
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.bin .sub (.exponentField "t") (.f32Lit 127 0))).print =
  "fn f(t: f32) -> f32 {\n    return f32((bitcast<u32>(t) >> 23u) & 255u) - 127.;\n}"
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.exponentField "t")).evalF32 Binary32.rne [.inr 0x40400000] =
  some 0x43000000
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.exponentField "t")).evalF32 Binary32.rne [.inr 0x7F800000] =
  none
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.bitcastF32 (.u32Of (.var "t")))).evalF32
  Binary32.rne [.inr 0x4F800000] = none
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.trunc (.f32Lit 25 1))).evalF32 Binary32.rne [.inr 0] = none
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.bin .sub (.var "t") (.floor (.var "t")))).print =
  "fn f(t: f32) -> f32 {\n    return t - floor(t);\n}"
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.floor (.var "t"))).evalF32 Binary32.rne [.inr 0xBF000000] =
  some 0xBF800000
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.floor (.f32Lit 25 1))).evalF32 Binary32.rne [.inr 0] = none
-- Unary minus: `--` is never printed; a call needs no parentheses.
#guard (Expr.neg (.neg (.var "x"))).print = "-(-x)"
#guard (Expr.neg (.bin .add (.var "a") (.var "b"))).print = "-(a + b)"
#guard (Expr.bin .sub (.var "a") (.neg (.var "b"))).print = "a - -b"
#guard (Expr.sqrt (.neg (.var "x"))).print = "sqrt(-x)"
#guard (Expr.neg (.sqrt (.var "x"))).print = "-sqrt(x)"
#guard (Expr.neg (.f32Of (.var "n"))).print = "-f32(n)"
#guard (Expr.neg (.f32Lit 15 1)).print = "-1.5"
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.neg (.f32Lit 15 1))).evalF32 Binary32.rne [.inr 0] =
  some 0xBFC00000
#guard (F32FnDef.mk "f" [("t", .f32)] [] [] (.sqrt (.neg (.f32Lit 15 1)))).evalF32 Binary32.rne
  [.inr 0] = none
#guard (F32FnDef.mk "f" [("x", .u32)] [] [] (.bin .mul (.f32Of (.var "x")) (.f32Lit 5 1))).evalF32
  Binary32.rne [.inl 3] = some 0x3FC00000
-- An `f32` operation on two literals is a const-expression and is not given a value.
#guard (F32FnDef.mk "f" [("x", .u32)] [] [] (.bin .mul (.f32Lit 2 0) (.f32Lit 3 0))).evalF32
  Binary32.rne [.inl 3] = none
#guard (F32FnDef.mk "f" [("x", .u32)] [] [] (.bin .div (.f32Lit 2 0) (.f32Lit 3 0))).noConstArith = false
#guard (F32FnDef.mk "f" [("w", .f32)] [] [("x", .bin .div (.paren (.var "w")) (.paren (.f32Lit 10000 1)))]
  (.bin .mul (.paren (.var "x")) (.paren (.var "x")))).print =
  "fn f(w: f32) -> f32 {\n    let x: f32 = (w) / (1000.0);\n    return (x) * (x);\n}"
#guard (F32FnDef.mk "f" [("w", .f32)] [] [("x", .bin .div (.paren (.var "w")) (.paren (.f32Lit 10000 1)))]
  (.bin .mul (.paren (.var "x")) (.paren (.var "x")))).evalF32 Binary32.rne [.inr 0x447A0000] =
  some 0x3F800000
-- A declaration whose initializer is a const-expression `*` makes the function fail the check.
#guard (F32FnDef.mk "f" [("w", .f32)] [] [("x", .bin .mul (.f32Lit 2 0) (.f32Lit 3 0))]
  (.var "w")).noConstArith = false

#guard (ArrayFnDef.mk "f" ["a", "b"] [.varDecl "y" (.bin .xor (.var "a") (.var "b"))]
  [.var "y", .bin .shl (.var "a") (.lit 1)]).print =
  "fn f(a: u32, b: u32) -> array<u32, 2> {\n    var y = a ^ b;\n" ++
  "    return array<u32, 2>(y, a << 1u);\n}"
#guard (ArrayFnDef.mk "f" ["a", "b"] [.varDecl "y" (.bin .xor (.var "a") (.var "b"))]
  [.var "y", .bin .shl (.var "a") (.lit 1)]).eval [5, 3] = some [6, 10]
#guard (ArrayFnDef.mk "f" ["a"] [] []).eval [5] = none
#guard (ArrayFnDef.mk "f" ["a"] [.varDecl "a" (.var "a")] [.var "a"]).eval [5] = none
#guard (ArrayFnDef.mk "f" ["a"] [.varDecl "y" (.var "a"), .varDecl "y" (.var "a")] [.var "y"]).eval [5] = none
#guard (InPlaceFnDef.mk "f" "state" ["a", "b"] [.varDecl "y" (.bin .xor (.var "a") (.var "b"))]
  [.var "y", .var "a"]).print =
  "fn f(state: ptr<function, array<u32, 2>>) {\n    let a = (*state)[0u];\n" ++
  "    let b = (*state)[1u];\n    var y = a ^ b;\n    *state = array<u32, 2>(y, a);\n}"
#guard (InPlaceFnDef.mk "f" "state" ["a", "b"] [.varDecl "y" (.bin .xor (.var "a") (.var "b"))]
  [.var "y", .var "a"]).run [5, 3] = some [6, 5]
#guard (InPlaceFnDef.mk "f" "state" ["a", "b"] [] [.var "a", .var "b"]).run [5] = none
#guard (InPlaceFnDef.mk "f" "state" [] [] []).run [] = none
#guard (InPlaceFnDef.mk "f" "state" ["state"] [] [.var "state"]).run [5] = none
#guard (InPlaceFnDef.mk "f" "state" ["a"] [.varDecl "a" (.var "a")] [.var "a"]).run [5] = none
#guard (InPlaceFnDef.mk "f" "state" ["a"] [] [.bin .add (.lit 1) (.lit 2)]).noConstArith = false
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .or (.bin .and (.var "a") (.var "b")) (.lit 1))).eval
  [6, 3] = some 3
#guard (Expr.bin .or (.bin .and (.var "a") (.var "b")) (.lit 1)).print = "(a & b) | 1u"
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .rem (.var "a") (.var "b"))).eval [100, 7] = some 2
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .rem (.var "a") (.var "b"))).eval [100, 0] = none
#guard (U32FnDef.mk "f" ["a"] [] (.bin .rem (.lit 7) (.lit 4))).eval [0] = some 3
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .div (.var "a") (.var "b"))).eval [100, 7] = some 14
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .div (.var "a") (.var "b"))).eval [100, 0] = none
#guard (U32FnDef.mk "f" ["a"] [] (.bin .div (.lit 7) (.lit 2))).eval [0] = none
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .shl (.var "a") (.var "b"))).eval [1, 31] = some 0x80000000
#guard (U32FnDef.mk "f" ["a", "b"] [] (.bin .shr (.var "a") (.var "b"))).eval [1, 32] = none
#guard (Expr.bin .shr (.var "a") (.bin .and (.var "k") (.lit 31))).print = "a >> (k & 31u)"
#guard (Expr.bin .rem (.var "r") (.select .eq (.var "b") (.lit 0) (.lit 1) (.var "b"))).print =
  "r % select(b, 1u, b == 0u)"
#guard (Expr.select .lt (.bin .xor (.var "a") (.var "b")) (.var "t") (.lit 0) (.lit 1)).print =
  "select(1u, 0u, (a ^ b) < t)"
#guard (U32FnDef.mk "f" ["a", "b"] [] (.select .lt (.var "a") (.var "b") (.lit 1) (.lit 0))).eval
  [0xFFFFFFFF, 1] = some 0
#guard (U32FnDef.mk "f" ["a", "b"] [] (.select .eq (.var "a") (.var "b") (.var "a") (.lit 9))).eval
  [3, 3] = some 3
-- All three arguments of `select` are evaluated.
#guard (U32FnDef.mk "f" ["a", "b"] [] (.select .eq (.var "b") (.lit 0) (.lit 1)
  (.bin .rem (.var "a") (.var "b")))).eval [5, 0] = none
-- A `select` whose condition reads a variable is not a const-expression.
#guard (U32FnDef.mk "f" ["a"] [] (.bin .add (.select .lt (.var "a") (.lit 2) (.lit 1) (.lit 0)) (.lit 1))).eval
  [1] = some 2

-- `for`: `s` gets `a + 0 + 1 + 2 + 3`; the body's `var` is gone after each run.
#guard (ArrayFnDef.mk "f" ["a"] [.varDecl "s" (.var "a"),
  .forRange "i" 4 [.varDecl "t" (.var "i"), .assign "s" (.bin .add (.var "s") (.var "t"))]]
  [.var "s"]).print =
  "fn f(a: u32) -> array<u32, 1> {\n    var s = a;\n    for (var i = 0u; i < 4u; i++) {\n" ++
  "        var t = i;\n        s = s + t;\n    }\n    return array<u32, 1>(s);\n}"
#guard (ArrayFnDef.mk "f" ["a"] [.varDecl "s" (.var "a"),
  .forRange "i" 4 [.varDecl "t" (.var "i"), .assign "s" (.bin .add (.var "s") (.var "t"))]]
  [.var "s"]).eval [10] = some [16]
#guard (U32FnDef.mk "f" ["a"] [.forRange "i" 4 [.varDecl "t" (.var "i")]] (.var "t")).eval [10] = none
-- Stricter than WGSL: the counter is not assigned, and its name is not declared in the body.
#guard (U32FnDef.mk "f" ["a"] [.forRange "i" 4 [.assign "i" (.var "a")]] (.var "a")).eval [10] = none
#guard (U32FnDef.mk "f" ["a"] [.forRange "i" 4 [.varDecl "i" (.var "a")]] (.var "a")).eval [10] = none
#guard (U32FnDef.mk "f" ["a"] [.forRange "i" (2 ^ 32) []] (.var "a")).eval [10] = none
#guard (Stmt.forRange "i" 2 [.forRange "j" 3 [.assign "s" (.var "j")]]).print =
  "for (var i = 0u; i < 2u; i++) {\n    for (var j = 0u; j < 3u; j++) {\n        s = j;\n    }\n}"
-- A const-expression `+` in a loop body is found.
#guard (U32FnDef.mk "f" ["a"] [.forRange "i" 2 [.varDecl "t" (.bin .add (.lit 1) (.lit 2))]] (.var "a")
  ).noConstArith = false
#guard (U32FnDef.mk "f" ["a"] [.forRange "i" 2 [.varDecl "t" (.bin .add (.var "i") (.lit 2))]] (.var "a")
  ).noConstArith

end Evidentc.Wgsl
