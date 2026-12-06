# f32-neg-print

Does the shared printer of evidentc put unary minus (`Evidentc.Ir.FExpr.neg`, Rust and WGSL
`-e`) where it means what the AST says? A method call binds tighter than unary minus in Rust,
so `(-x).sqrt()` printed without its parentheses is `-(x.sqrt())`; `-x as f32` is
`(-x) as f32`; `--` is a token of WGSL (the decrement), and `--x` is linted in Rust. The
printers' rules are not proven; this experiment tests them on the printed text.

`F32NegPrint.fixed` holds 14 expressions chosen for these cases (a negated receiver of
`sqrt`, `trunc` and `floor`, a negated call, double and triple negation, a negated conversion,
`a - -b`, a negated sum, negated literals, `-0.0`, a negated choice), and `F32NegPrint.random`
the checked ones of 60 pseudo-random expressions of depth at most 4 (a fixed linear
congruential generator; an inner node is a negation with probability 3/14, and can also be
`+`, `-`, `*`, `/`, `sqrt`, `floor`, `trunc`, a conversion from `u32`, a choice `selectLt` or a
bit cast `ofBits` of a shifted word). Each is the result of a
function `c<i>(x, a, b: f32, n: u32) -> f32`, lowered by `Ir.F32Program.toRust` and
`Ir.F32Program.toWgsl` and printed.

## Claims

- **Proven:** every expression of `fixed` is a checked program (`F32NegPrint.fixed_checked`),
  so its Rust and WGSL functions have the IR's value over every binary32 interface
  (`Evidentc.Ir.F32Program.toRust?_eval`, `Evidentc.Ir.F32Program.toWgsl?_eval`).
- **Tested** (check.sh; syn 2.0.119 and naga 30.0.2 as crates, naga-cli 30.0.2, rustc 1.97.1,
  on Linux x86_64): the printed Rust parsed with syn and the printed WGSL parsed and validated
  with naga give, for every function, the tree it was printed from (`F32NegPrint.rustForm`,
  `F32NegPrint.wgslForm`; parentheses count through the tree only, and in WGSL a constant of
  literals and negations counts as its value, since naga folds it; a node kind that a side does
  not handle is written with its kind and side, `(other:<constructor>)`, `(other:syn:<kind>)`,
  `(other:naga:<kind>)`, so two such nodes are never equal); the printed Rust compiles
  with `rustc -D warnings` (the unused parameters allowed); naga-cli validates the WGSL.
  Teeth: the Rust text with the parentheses of a negated receiver dropped, or with
  `-(n as f32)` written `-n as f32`, still parses and fails the comparison of trees; the WGSL
  text with `-(-x)` written `--x` does not parse (naga: expected expression, found `--`), and
  the Rust text with it does not compile under `-D warnings` (rustc: use of a double
  negation). On the last run: 61 functions in each language (14 fixed, 47 random), all 122
  equal; the receiver teeth changed 6 Rust functions and the conversion teeth 1 (the numbers
  check.sh prints).
- **Not tested:** other printers than those of `Evidentc.Target.Rust` and
  `Evidentc.Target.Wgsl`; what a target computes for `-e` (assumed, see
  `Evidentc.Target.Rust` and `Evidentc.Target.Wgsl`). The generator of `experiments/ir-fuzz`
  does not produce `neg`; extending it is later work.

## Size

The guide for this experiment was about 150 lines; it has 323 (`F32NegPrint.lean` 121,
`Main.lean` 27, `parse-check/src/main.rs` 175, without check.sh and this README). Most of the Rust
(about 125 lines) writes the syn and naga trees in one common form, so that both can be
compared with the form printed from the IR.

## Placement

One unit, `f32-neg-print/package`, is proposed for `test-infrastructure` in
`governance/units.json`: it is a reusable check of the printers (parse the printed text back and
compare trees), not a part of them. The claim that it is reusable is weak: the check is
specialised to negation, and compares trees only for the node kinds it handles. It is not placed.

## Running

```sh
bash experiments/f32-neg-print/check.sh
```
