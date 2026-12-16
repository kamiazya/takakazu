# Research: a status/value realization of declared outcomes over `Ir.ArrayProgram`

This is a candidate fragment under research. Nothing here is a guarantee of the Rust or WGSL
backend. The modules `Evidentc.Outcomes.StatusValue` and `Evidentc.Outcomes.StatusValue.*` are
not imported by `Evidentc.lean` or by any entry module, no existing lowering entry point
(`Ir.ArrayProgram.toRust?`, `Ir.ArrayProgram.toWgsl?`) is widened, and no capability table,
`Backend.Target`, manifest or generated output refers to them.

## Pre-registration

Written before any proof of this study, and not changed afterwards. A criterion that turns out
to be wrong is recorded under Findings, not edited here.

### Question

Can the declared outcomes of `Evidentc.Outcomes` (`Outcome`, `Decl`, `Requirement`,
`Certified`) be realized by an ordinary `Ir.ArrayProgram` that returns two words
`[status, value]`, so that the Rust and WGSL functions produced by the existing checked
lowerings return, after decoding, exactly the declared outcome?

### Hypothesis H1

A generic status/value encoding of `Outcome (BitVec 32) (BitVec 32)` over `Ir.ArrayProgram`
with results `[status, value]` yields `Certified` realizations whose Rust and WGSL lowerings,
decoded, equal the declared outcome, without changing `Ir`, `Transform.Checked`,
`Refusal.Kind` or the target ASTs, and reusing `Evidentc.Outcomes` (`Decl`, `Certified`)
rather than duplicating it.

The encoding: status `0` is success and the value word is the value; status `i + 1` is the
`i`-th declared failure (in the declaration's order of precedence) and the value word is its
payload. The decoder is a total Lean function from word lists to `Option Outcome`.

### Instances

* `divChecked`: `u32` `a / b`, one failure `zeroDivisor` of kind `mathematical` where `b = 0`;
  the quotient is computed on the substituted divisor `select(b == 0, 1, b)`.
* `addChecked`: `u32` `a + b`, one failure `overflow` of kind `realization` where
  `a + b ≥ 2^32` (stated on natural numbers, not through the carry test).

Each instance declares one failure only, so a precedence control needs a declaration with two
overlapping failures. If one is needed it is added as a third instance combining both
(`zeroDivisor` before `overflow`), and is reported as such.

### Acceptance criteria

1. `Certified req d impl` for both instances, checked by the kernel.
2. For both instances, theorems about the Rust and WGSL lowerings (`rust_*`, `wgsl_*`) that
   follow from the existing theorems `Ir.ArrayProgram.toRust_eval` and
   `Ir.ArrayProgram.toWgsl_eval` (or their `toRust?`/`toWgsl?` forms), with
   `ArrayProgram.checked` decided by the kernel: on every declared input, the decoded output of
   the lowered function is the declared outcome.
3. The decoder is total (a Lean function, defined on every word list), and the encoding is
   injective on the declared outcomes: decoding an encoded declared outcome gives it back, and
   the status codes of success and of the declared failures are pairwise distinct.
4. No change to `Evidentc.Ir`, `Evidentc.Transform.Checked`, `Refusal.Kind` or the target ASTs.
5. Axioms: only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`,
   no `bv_decide`.

### Negative controls (each proven)

* N1: the unguarded `a / b` is rejected by the IR check (`ArrayProgram.checked = false`, via
  `Expr.nonZero`), and so by both checked lowerings.
* N2: an always-error impostor program is refuted by a concrete counterexample input.
* N3: a swapped-precedence variant (overflow reported where `zeroDivisor` is expected, or the
  reverse) is refuted by a concrete counterexample input.
* N4: a status code collision (two declared failures with one status code) is refuted: no
  decoder recovers the declared outcomes from it.

### Non-vacuity

At least one concrete success and each declared failure reached, decided by `decide` or `rfl`
on `BitVec` inputs, through the lowered Rust and WGSL functions.

### What would refute H1, or show it needs an IR change

* a needed property of the lowered code that the existing lowering theorems do not give;
* an instance that is not `ArrayProgram.checked` in any status/value form;
* a need to change `Ir`, `Checked`, `Refusal.Kind` or a target AST.

### Scope and assumptions

Results hold relative to the semantics of the IR and of the Rust and WGSL ASTs in
`Evidentc.Target.Rust` and `Evidentc.Target.Wgsl`, and to the printers' faithfulness to those
ASTs, which this study does not re-establish. No target code is compiled or run here.

## Findings

Recorded after the proofs. The pre-registration above is unchanged.

* H1 holds in its stated scope. `Realizes` bundles decoding on every declared input with
  `Evidentc.Outcomes.Certified` of the realized outcome function (no copy of `Decl` or
  `Certified`). `div_realizes`, `add_realizes` and `sumDiv_realizes` prove it for the three
  programs. `div_rust`, `div_wgsl`, `add_rust`, `add_wgsl`, `sumDiv_rust` and `sumDiv_wgsl` prove
  that the lowered functions are `Certified` realizations too. `div_rust_eq`, `div_wgsl_eq`,
  `add_rust_eq` and `add_wgsl_eq` give the decoded result in closed form on every input. These
  follow from `Ir.ArrayProgram.toRust_eval` and `Ir.ArrayProgram.toWgsl_eval`, with
  `ArrayProgram.checked` decided by the kernel (`div_checked`, `add_checked`,
  `sumDiv_checked`). No change was made to `Evidentc.Ir`, `Transform.Checked`, `Refusal.Kind`
  or a target AST.
* Criterion 3 holds with an explicit bound. `decode_encode` and `encode_injective` hold when
  there are fewer than `2^32` failure names. `code_wraps` shows that the bound is needed: the
  code of position `2^32 - 1` is the success code.
* As foreseen in the pre-registration, the precedence control needed a third declaration.
  `sumDivDecl` is `(a + b) / c`, with `zeroDivisor` before `overflow`. Its overflow is the
  overflow of the intermediate sum, a realization limit of this algorithm that the declaration
  states. It is not a claim that `(a + b) / c` is unrepresentable.
* The IR semantics does not see the guard. `unguarded_eval_eq` proves that the unguarded
  program returns the same words as `divProg` on every input, because the IR gives `a / 0 = 0`.
  A decoded IR result that matches the declaration therefore does not show that the division is
  safe. That evidence comes from `ArrayProgram.checked` (`Expr.nonZero`) and from the target
  AST semantics, which give `/ 0` no value (`unguarded_rust_none`, `unguarded_wgsl_none`).
* The semantics of the Rust AST evaluates both values of an `if`. That is stricter than Rust,
  so the unguarded division has no value there either. Before the proof, the expected result
  was a value (lazy `if`). That expectation was refuted and the theorem records what holds.
* `ArrayProgram.checked` accepts the impostor and the swapped-precedence program
  (`alwaysErr_checked`, `swapped_checked`). That is expected: the IR check is about definedness,
  not meaning. Only `Certified` rejects them.
* The two words are still only a value for the IR and the targets. The emitted Rust function
  returns `[u32; 2]` and the WGSL function returns `array<u32, 2>`. The status table
  (`names d`, which depends on the order of `d.failures`), the input encoding `enc` and the
  decoder are host-side and trusted. A Rust `Result` or a typed WGSL status needs a new lowering
  entry point, which this study does not attempt. That is the gap that remains open.

### After the independent review

* `Realizes` does not express safety. `unguarded_realizes` proves `Realizes divReq divDecl
  divUnguarded enc2` for the program that divides by `b` itself, since the IR defines
  `a / 0 = 0`. The safety of the lowered code rests only on the hypothesis `hc : p.checked` of
  the lifting theorems (`Realizes.rust`, `Realizes.wgsl` and the others), and through it on
  `Ir.ArrayProgram.toRust_eval` and `toWgsl_eval`. The docstring of `Realizes` says so.
* `unguarded_rust_none` and `unguarded_wgsl_none` are facts about the AST models, not about the
  targets. The model of the Rust AST evaluates both values of an `if`, which is stricter than
  Rust. The model of the WGSL AST gives a division by zero no value, whereas WGSL defines a
  non-constant `u32` division by zero at run time (the result is the dividend `e1`).
* Non-vacuity of `sumDiv` now covers both targets: `sumDiv_rust_ok` and `sumDiv_wgsl_overflow`
  were added. `sumDiv_rust_eq` and `sumDiv_wgsl_eq` give the decoded result in closed form
  (`sumDivOutcome`) on every input.

## Placement

This is research on a branch, kept as candidate modules of `Evidentc` that no root module or
entry module imports. The backend lifecycle policy, *Development of existing backends*,
condition 5, describes such modules. No `experiments/` entry was created. Moving the result
anywhere is a separate decision under the placement policy.
