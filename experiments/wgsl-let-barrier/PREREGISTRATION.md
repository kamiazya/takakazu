# wgsl-let-barrier: pre-registration

This document was written before any definition, proof, script or code of the experiment it
describes, and is committed alone. It fixes the question, the definitions, the hypotheses, the
observation protocol and its decision rule, the predictions, the controls, what would refute each
hypothesis, the stopping rule and the records, so that the results in `README.md` can be read
against it. It is not updated as the work changes; a later deviation is recorded in `README.md`
with its reason. The skeleton of the experiment (`scripts/new-experiment.py wgsl-let-barrier`,
library `WgslLetBarrier`) and its unit file are committed after this document, not with it.

Line numbers cited as `path:line` without a further note are those of the main branch at
f17a826, which carries the fix for `Expr.neg` (#482). The files that the recount under the narrow
counting reading changes and that are cited here (`experiments/wgsl-reassociation/README.md`,
`experiments/f32-maxnum/README.md` and `experiments/f32-maxnum/Main.lean`) are cited as they are
at a7ae8b5, the head of the recount's pull request (#486, branch narrow-counting-wgsl): **those
citations are at a7ae8b5**, and they are marked "(a7ae8b5)". If the text of #486 as merged
differs from a7ae8b5, these citations are to be re-checked against it before implementation, and
a changed line is recorded in `README.md`.

Notation: `rne` is `Evidentc.Binary32.rne`. `ops` ranges over every binary32 interface
(`Binary32Ops`), as in `F32Program.evalWith`. **Kernel-decided** means proven by `decide` or `rfl`
in the Lean kernel; it excludes `#guard` (which is evaluated by the compiled program, not checked
by the kernel) and `native_decide` (`Lean.ofReduceBool`), which is not used. The word is used in
this sense only. "Prediction (made now)" marks a prediction made in this document, before any
definition, proof or run. "The tree's value" of a WGSL function is `Wgsl.F32FnDef.evalF32 rne`,
and on the CPU the value of the Rust function printed from the same `F32Program` (section 5.3).

## 0. Premise

The fix that adds the case `Expr.neg` to wgsl-reassociation (#482) is on main at f17a826
(`WgslReassociation/Admits.lean:64`, `WgslReassociation/Exposure.lean:34`,
`WgslReassociation/Controls.lean:22`; `experiments/wgsl-reassociation/README.md:367-380`
(a7ae8b5)), so wgsl-reassociation, which this experiment requires, builds on main. Implementation
starts only after the one remaining change is merged into main: the recount of wgsl-reassociation's
records under the narrow counting reading (#486, branch narrow-counting-wgsl, head a7ae8b5). This
document assumes the form main has at f17a826, which the recount does not change: `exposed` and
`fnExposed` in `WgslReassociation/Exposure.lean`, `inlineExpr` and `fnExposedInlined` in
`WgslReassociation/Controls.lean`, `chains` and `examined` in `WgslReassociation/Application.lean`,
and `Admits` with the case `neg`.

What changes if the recount merges differently:

- **`Expr.neg` treated otherwise**: this did not happen. #482 was merged as above: a negation is
  a term that starts no chain (`WgslReassociation/Exposure.lean:34`), and section 3.2 follows it.
  The functions of section 3.6 print no negation inside a chain of `+` or `*` (F1–F4 none at all;
  the twelve of `examined` none, `experiments/wgsl-reassociation/README.md:377-378` (a7ae8b5)).
- **Names or modules moved** (for example `fnExposedInlined` moved into `Exposure.lean`): the
  imports and citations change; no definition here changes. Recorded as a departure.
- **The recount not merged, or merged under another reading**: the statuses of wgsl-reassociation's
  claims change (under the broad reading every one of them was unknown,
  `experiments/wgsl-reassociation/README.md:85-144` (a7ae8b5)). This experiment uses its
  *definitions* (`exposed`, `fnExposed`, `fnExposedInlined`, `examined`; `Admits` as the
  definition the classifier of section 3.7 follows) and none of its *theorems* in a proof. Its
  claim `admits_unexposed_unique` (theorems `fnAdmits_iff_evalF32`,
  `WgslReassociation/Exposure.lean:171`, and for `rne` `rne_fnAdmits_iff`,
  `WgslReassociation/Comm.lean:50`, which rests on H3; `README.md:187-188` (a7ae8b5)), that an
  unexposed function has one admitted value under `rne`, is used only in reading H2 and H3, and
  that reading holds only under Admits' choice that a let is a term (section 1.1): it says nothing
  about a driver that regroups across a `let`. If that claim is not proven on main, every such
  reading here is stated "assuming `admits_unexposed_unique` (unknown)". The counting convention
  of section 12 is fixed here and does not depend on that merge.

## 1. Question

Issue #443 reports that Mesa lavapipe (25.2.8, LLVM 20.1.2, through wgpu 30.0.2 and naga 30.0.2)
computed the generated WGSL `((rl*rl)*rl)*k1 - ((rm*rm)*rm)*k2` as
`(rl*(rl*k1))*rl - (rm*(rm*k2))*rm` on every point of its run, and as written on 39% of them, while
`(r*r)*r` and `(l + a*k1) + b*k2` agreed with the order written on every point. Its third
"done when" item asks, optionally, for "a lowering that keeps the order on drivers that honour it,
with the conditions stated". Items 1 and 2 (a relational semantics that admits reassociation, and
an exposure check) are answered by `experiments/wgsl-reassociation`
(`experiments/wgsl-reassociation/PREREGISTRATION.md:30-38`), which left item 3 out of
scope.

This experiment asks: can the generated WGSL keep a chain of three or more `+` or `*` terms from
being reassociated by splitting the chain with `let` declarations? Concretely: is there a
transformation of `F32Program`s that binds every inner grouping of such a chain to a fresh `let`,
proven to keep the value over every binary32 interface, after which `fnExposed` is false; and, on
CI's lavapipe, does the let-split WGSL return the tree's value on the inputs where the original
WGSL is reassociated?

Out of scope: any driver-specific means (attributes, decorations, fused multiply-add flags, the
run-time XOR guard of `experiments/float-float`); fusion and rewrites through `-` or `/`; any
change to `Evidentc/`, `std/` or another experiment's Lean code or output, except the additions to
`experiments/gpu-conformance` named in section 5.5; any change to a workflow (section 5.5); a
claim about what WGSL allows across a `let` (decision (c)); any driver but CI's lavapipe; a bound
on the reassociated values.

### 1.1 Decisions of the maintainer (decision table)

Three questions were settled before writing. Each is stated with the answer chosen and where this
document applies it.

| | Question | Decision of the maintainer | Applied in |
|---|---|---|---|
| (a) | What does the lowering do to keep the order? | Only the `let` transformation: split every chain of three or more `+` or `*` terms (a chain as `exposed` defines it) by binding inner groupings to fresh `let` declarations, and prove that it keeps the value over every binary32 interface, as `F32Program.rewrite_evalWith` does. No driver-specific means: no attributes, no fused multiply-add flags. | sections 3.2–3.4, H1 |
| (b) | Where is the order judged? | On CI's lavapipe, the `gpu-conformance` workflow. | sections 5, 5.5, H3 |
| (c) | What is said about the `let` as a barrier? | That a `let` is a barrier to reassociation is written as an observation only, not as a claim about WGSL. | sections 5.4, 10, H3 |

The repository does not settle whether WGSL lets an implementation regroup across a `let`:
`Admits` treats a `let` as a term and states that this is not settled
(`experiments/wgsl-reassociation/PREREGISTRATION.md:119-121`;
`experiments/wgsl-reassociation/README.md:229-235` (a7ae8b5)), and the repository holds only a
paraphrase of § 15.7.5 (`Evidentc/Target/Wgsl.lean:310-313`). Decision (c) follows from that.

## 2. Searched before writing

- `Evidentc/Ir.lean:1269-1305`: `FExpr`, with `add`, `mul`, `sub`, `div`, `neg`, `pow`, `sqrt`,
  `trunc`, `floor`, `selectLt`, `ofU32`, `ofBits`, and no parentheses node.
  `Evidentc/Ir.lean:1308-1314`: `F32Program` (`params`, `body`, `decls`, `result`);
  `execFDecls` evaluates each declaration once and binds it in front (`:1455-1457`);
  `F32Program.evalWith` (`:1460-1466`); `declNamesFresh` (`:1772-1774`); `checked`
  (`:1878-1883`), which requires every declaration to be read and every `f32` operation to have an
  operand that reads a variable.
- `Evidentc/Ir/F32Rewrite.lean`: the model of a value-preserving rewrite that introduces
  declarations. `FExpr.expandPow` (`:100-114`) and `FExpr.evalWith_expandPow` (`:117`);
  `F32Program.share` (`:347-350`), which appends a declaration only when the result does not
  mention its name; `F32Program.evalWith_congr` (`:354`); `shareAll` (`:391-399`), which keeps a
  step only when the program stays `checked`; `rewrite_evalWith` (`:457-458`), `rewrite_checked`
  (`:478`), `rewrite_toRust?_eval` (`:487`), `rewrite_toWgsl?_eval` (`:494`). Its negative control
  `reassociate` (`:850-865`) shows that reassociating `(a + b) + c` changes the bits under `rne`.
  On a large program, deciding `checked` of a rewritten program in the kernel took 5.7 GB
  (`:816-821`).
- `Evidentc/Ir/WgslLower.lean`: `Ir.FExpr.toWgsl` (`:771-785`) prints every operand of `+`, `-`,
  `*`, `/` in parentheses; a power `x ^ n` prints as the product tree `Ir.FExpr.powTree x n`
  (`Ir.FExpr.powToWgsl` `:763-764`, `Ir.FExpr.toWgsl_pow` `:838-844`), so `x ^ 3` is a chain of
  three terms; `Ir.F32Program.toWgsl` (`:846-851`) prints each declaration as `let x: f32 = e;`;
  `toWgsl_evalF32` (`:959`), `toWgsl?_eval` (`:1043-1051`), `toWgsl?_ok_iff` (`:1065`).
  `Evidentc/Ir/RustLower.lean`: `Ir.F32Program.toRust` (`:661`), `toRust?` (`:776`),
  `toRust?_eval` (`:782`).
- `Evidentc/Target/Wgsl.lean:243-251`: the AST's `let x: f32 = e;` evaluates `e` once and binds
  `x`, and is not a const-expression; `:310-313`: the paraphrase of § 15.7.5 (an implementation
  may reorder and fuse operations; the semantics evaluates the tree as written).
- `experiments/wgsl-reassociation` (on main at f17a826, with the case `neg`): `chainLen` and
  `exposed` (`WgslReassociation/Exposure.lean:25-36`): parentheses and nodes of the same operator
  are flattened, any other node (a variable, a `let`-bound name included) is a term, and a node `+`
  or `*` with `chainLen ≥ 3` makes the expression exposed; `fnExposed` (`:39-40`): the result or
  some `let` initializer is exposed. `inlineExpr`, `inlined`, `fnExposedInlined`
  (`WgslReassociation/Controls.lean:18-39`), and control C8, "a let is a barrier for fnExposed, not
  for fnExposedInlined" (`:182-191`). `Combines`, `Admits`, `FnAdmits`
  (`WgslReassociation/Admits.lean:26-29`, `:54-73` with the case `neg` at `:64`, `:92-96`): every
  maximal chain may be evaluated over any permutation and grouping of its terms. `examined`
  (`WgslReassociation/Application.lean:86-95`): twelve functions, of which five are exposed
  (`dekker_two_prod_err`, `log_f32`, `sin_f32`, `cos_f32`, `rings_f32`) and one more, `rayleigh`,
  only with its `let`s inlined (`README.md:269-278` (a7ae8b5)). The search for control inputs
  (`Search.lean:14-37`): xorshift32 (13, 17, 5), seed `0x2545F491`, inputs in `[1, 2)`, at most
  `2^20` draws; its record (`records/control-search.json:1`): C1 `r = 0x3f974626`, tree
  `0x3e29079b`, `(r*(r*k))*r` `0x3e29079c`; C2 `l, a, b = 0x3f974626, 0x3fadbbaf, 0x3fd75123`; C5
  `a, b = 0x3fa4b63a, 0x3f9a74ab`. Its lakefile requires two-sum, posterize-f32, f32-transcendentals
  and dimensioned-quantities by path (`lakefile.toml:12-27`), and dimensioned-quantities requires
  fixed-point (`README.md:340-341` (a7ae8b5)).
- Every function of `examined` is an `F32Program` lowered by `toWgsl`, for example
  `experiments/two-sum/TwoSum/Programs.lean:141-144`,
  `experiments/f32-transcendentals/F32Transcendentals/LogKernel.lean:34`,
  `experiments/dimensioned-quantities/Dimensioned/Instance.lean:92`, so a transformation of
  `F32Program` applies to all of them.
- **Lavapipe and `let`, as recorded.** FastTwoSum's error term is printed as
  `let s = a + b; let z = s - a; return b - z;` (`experiments/two-sum/TwoSum/Programs.lean:33-38`).
  On lavapipe 25.2.8 its GPU value was `0` where the CPU's was not on every failing pair, which is
  what `(a + b) − a ↦ b` gives (`experiments/gpu-conformance/README.md:223`): the rewrite reached
  through the `let` of `s`. In float-float, a copy in which every `let` passes through a bit cast
  round trip gave the same failures, and only a run-time XOR with a zero read from a buffer removed
  them (`experiments/gpu-conformance/README.md:231`, `:237-238`). Dekker's TwoProd, whose result is
  a `+` chain of four terms, had the CPU's bits on every pair (`:224`).
- **CI's lavapipe.** The `gpu-conformance` workflow runs on `ubuntu-26.04`
  (`.github/workflows/gpu-conformance.yml:44`), runs `run.sh` and the posterize run, generating
  posterize-f32's output with Lean in the job (`:52-59`, `:74-90`). Its driver is Mesa
  26.2.4-1ubuntu1~26.04.1, LLVM 22.1.2 (`experiments/gpu-conformance/README.md:61`, `:276`), not
  the 25.2.8 of #443 and of the two-sum and float-float records. A run script records what it
  observed and fails unless the record equals the committed one, the date apart (`:53`).
- `docs/placement-policy.md`: destinations (`:31-41`), dependency closures (`:58`, `:80-81`,
  `:281`), the closure rule that forbids another experiment beside the own package of a shared
  core (`:310`).

## 3. Definitions fixed now

The transformation and its theorems are siblings of the library's, in the experiment, under the
namespace they would have in the library (`Evidentc.Ir`); the functions examined, the controls and
the generator are in the namespace `WgslLetBarrier`.

### 3.1 Chains

A chain is what `exposed` counts on the lowered WGSL. Since `Ir.FExpr.toWgsl` maps `add` and `mul`
to the same WGSL operator with parenthesized operands, and parentheses do not stop a chain, a
chain of `op ∈ {add, mul}` in an `FExpr` (after the powers are expanded) is a maximal tree of
nested `op` nodes; any other node (`sub`, `div`, `neg`, `sqrt`, `trunc`, `floor`, `selectLt`,
`ofU32`, `ofBits`, a variable, a literal, `x ^ 0`) is a term. A node `op a b` has a chain of at
least three terms exactly when it, or a node of the same chain, has an operand whose root is `op`.

### 3.2 The transformation

`F32Program.letSplitCore p`:

1. Every declaration and the result have their powers expanded (`FExpr.expandPow`, as in
   `F32Rewrite.lean:100-114`). This changes no printed WGSL (`Ir.FExpr.toWgsl_pow`).
2. Each expression is split by `FExpr.letSplit k e`, which returns the new declarations, the new
   expression and the next counter. On `add a b` (and on `mul a b`): split `a`, then `b` (with the
   counter after `a`); then, if the new `a` has the root `add` (`mul`), bind it to the next fresh
   name and use that variable in its place; then the same for the new `b`. So each grouping that is
   an operand of the same operator, the tree's own grouping, is bound to a `let`, inner ones
   first, and every chain of the lowered WGSL has at most two operands. On `sub`, `div`, `neg`,
   `sqrt`, `trunc`, `floor` and `selectLt`, the operands are split, left to right, and nothing is
   bound at that node. `var`, `lit`, `ofU32`, `ofBits` and `x ^ 0` are unchanged.
3. The declarations are processed in order, then the result. The new declarations of a
   declaration `(n, e)` are placed directly before it, in the order made; those of the result after
   the last declaration.

Example (F1 of section 3.6), printed (up to the printer's form of the literals):

```
let ord_0: f32 = (rl) * (rl);
let ord_1: f32 = (ord_0) * (rl);
let ord_2: f32 = (rm) * (rm);
let ord_3: f32 = (ord_2) * (rm);
return ((ord_1) * (4.0767416621)) - ((ord_3) * (3.3077115913));
```

Nothing is merged or duplicated: every operation of the original is written exactly once, with
the same operands, so the transformation removes no repeated work and adds none (H4). A program
with no chain of three or more terms has nothing to bind: its core is the program with powers
expanded, which differs from the program when it has a power (`x ^ 2` is expanded), so
`letSplit` (section 3.4) is defined to return the program itself, unchanged, whenever the core
binds nothing (control C1).

### 3.3 Names of the fresh declarations

`letSplitName k = "ord_" ++ toString k`, for `k = 0, 1, ...`, one counter per program, in the order
the declarations are made (section 3.2): `ord_0`, `ord_1`, ... as `shareName` gives `cse_0`, ...
(`Evidentc/Ir/Rewrite.lean:748`).

### 3.4 The guard and the value theorem

`F32Program.letSplit p` is `p` when `letSplitCore p` binds nothing. Otherwise it is
`letSplitCore p` when (i) no name `ord_k` it makes is a parameter, a
name of the `u32` statements (`stmtNames`, `declNames` of the body) or a declaration name of `p`,
nor mentioned (`FExpr.mentions`) by a declaration or the result of `p`, and (ii)
`(letSplitCore p).checked`; otherwise `p`, unchanged, as `shareAll` keeps a step only when the
program stays checked. It returns with the program a record of the number of `let`s bound, written
into the manifest.

The theorems (H1), over every interface `ops` and every argument list `args`:

- `F32Program.letSplit_evalWith`: `p.letSplit.evalWith ops args = p.evalWith ops args`, for every
  `p`, checked or not; `letSplit_eval` its case `rne`. Where a bound grouping has no value, the
  declaration or result that contained it has none either, since every operand of every operation
  is evaluated (`FExpr.evalWith_eq_none_of_contains`, `F32Rewrite.lean:278`).
- `F32Program.letSplit_checked`: `p.checked = true → p.letSplit.checked = true`. It is trivial
  by guard (ii) (and by the case that binds nothing): it holds whether or not the split happens.
  The only evidence that the split actually happens is H2's part (b) (section 3.5).
- Composed with the checked lowerings, as `rewrite_toWgsl?_eval` (`F32Rewrite.lean:494`):
  `letSplit_toWgsl?_eval` and `letSplit_toRust?_eval`: whenever `p.letSplit.toWgsl? name = .ok f`
  (`toRust?`), `f.evalF32 ops args = p.evalWith ops args`. These rest on the existing theorems
  `Ir.F32Program.toWgsl?_eval` and `Ir.F32Program.toRust?_eval`; no new lowering theorem is
  written.

### 3.5 Exposure after the transformation

For each function of section 3.6, kernel-decided: `fnExposed ((letSplit p).toWgsl name) = false`.
`fnExposedInlined` of the let-split function is evaluated and reported, and expected to equal that
of the original: inlining every `let` (`inlineExpr`) rebuilds the original tree up to parentheses,
so the chains are hidden by the `let`s syntactically, not removed. A general theorem (`fnExposed`
false after `letSplit` for every checked program) is not attempted.

Because deciding `checked` of a large program in the kernel can exceed the memory bound
(`F32Rewrite.lean:816-821`), each function's statement is decided in two parts: (a)
`fnExposed ((letSplitCore p).toWgsl name) = false`, and (b) `p.letSplit = p.letSplitCore` (the
guard passes) for a function whose core binds a `let`; for one whose core binds none, (b) is
`p.letSplit = p` (C1), and the statement follows from the original's `fnExposed` being false.
Both are to be kernel-decided under 4 GiB. If (b) cannot be decided within the
bound for a function, it is evaluated by `#guard` and the generator instead, and H2 is recorded
`unknown` for that function, with what was shown; the statement is not weakened.

### 3.6 The functions

Decision functions, fixed now (`F32Program`s with `f32` parameters, no statements, no
declarations; `k1`, `k2` of F1 are the first row of the published inverse OKLab matrix, written as
ten-digit literals; F3 and F4 are wgsl-reassociation's C1 and C2,
`WgslReassociation/Controls.lean:67-102`):

- **F1** `cube_lit_diff(rl, rm)`: `((rl*rl)*rl)*k1 - ((rm*rm)*rm)*k2`, `k1 = .lit 40767416621 10`
  (4.0767416621), `k2 = .lit 33077115913 10` (3.3077115913), the products written as `mul` nodes,
  not as powers: the issue's expression. `k1` and `−k2` are the published first row of the OKLab
  inverse matrix (+4.0767416621, −3.3077115913), and both literals satisfy `Binary32.literalOk`
  (`Evidentc/Target/Binary32.lean:929`: eleven digits, far below the largest finite value).
- **F2** `cube(r)`: `(r*r)*r`, the issue's second row. F2 has a single admitted value under
  `rne`: its chain has three equal terms, and the two groupings are equal by commutativity
  (`rne_comm`, `experiments/wgsl-reassociation/WgslReassociation/Comm.lean:40`). So the search of
  section 5.2 (ii) finds no input for F2, its verdict is "inconclusive: no power" by construction,
  and it is run as a control, not as a prediction (section 6).
- **F3** `cube_tenth(r)`: `((r*r)*r)*0.1` (`.lit 1 1`).
- **F4** `sum_lit(l, a, b)`: `(l + a*0.1) + b*0.3` (`.lit 1 1`, `.lit 3 1`), the issue's first row
  with wgsl-reassociation's constants.

Application functions: the `F32Program`s behind the twelve functions of `examined`
(`WgslReassociation/Application.lean:86-95`), each with a kernel-decided fact that its
`toWgsl` under its name is the entry of `examined`. Of these, run on the GPU (section 5.1): the five
exposed ones and `fast_two_sum_err`.

### 3.7 Admitted values, for classifying a difference

For a decision function `F` (none has a `let`) and an input, `A(F)` is the set of values that
`FnAdmits rne` gives, computed by enumeration, independently of the Lean code, from the
definition of `Admits` (`experiments/wgsl-reassociation/PREREGISTRATION.md:96-132`, written
before the case `neg`, and `WgslReassociation/Admits.lean:54-73`, with `neg` at `:64`):
each maximal chain takes, as its values, the values of every full binary tree over every
permutation of the values of its terms, each node rounded by binary32 round-to-nearest-even;
every other node is its operation on the values of its operands. For F1, `A(F1) = {x − y}` with
`x` over the values of the chain `[rl, rl, rl, k1]` and `y` over those of `[rm, rm, rm, k2]`. The
enumerator is hand-written Rust (`decide.rs`, section 9), with no crates. A difference of a GPU
result from the tree's value is **admitted** when the GPU value is in `A(F)` and is not the tree's
value. For the let-split version `S` of `F`, "a difference in the same way as an admitted
reassociation" means a GPU value of `S` in `A(F)` (the original's, which regroups across the
`let`s) other than the tree's. For `fast_two_sum_err`, which has no chain of three terms, `A` is
the tree's value alone. For the other application functions no `A` is computed (section 5.4).

## 4. Hypotheses

- **H1 (the transformation keeps the value; proven).** The definitions of sections 3.2–3.4 with
  `letSplit_evalWith` and `letSplit_eval` for every program, interface and argument list,
  `letSplit_checked`, and `letSplit_toWgsl?_eval` and `letSplit_toRust?_eval` composed with the
  existing lowering theorems.
- **H2 (no exposed chain after it; kernel-decided).** On F1–F4 and the twelve application
  functions: `fnExposed` of the original lowered function is as wgsl-reassociation records it
  (true for F1–F4 and the five exposed ones, false for the seven others), and after the
  transformation it is false for all sixteen, by the two parts of section 3.5. `fnExposedInlined`
  after the transformation is evaluated and reported (kernel-decided on F1–F4 only).
  Kernel-decided: the core of F1 is the program printed in section 3.2. H2 holds largely by
  construction: `fnExposed` counts a `let`-bound name as a term, so H2 says nothing about whether
  any implementation keeps the order; `fnExposedInlined` stays as the original's
  (`experiments/wgsl-reassociation/WgslReassociation/Exposure.lean:24-40`, `fnExposed` at
  `:39-40`; `fnExposedInlined` at `WgslReassociation/Controls.lean:38-39`).
- **H3 (the lavapipe observation; an observation, recorded tested, section 10).** The run of
  section 5 on CI's lavapipe, with its decision rule applied per decision function and the counts of section 5.4
  reported for the others. By decision (c) this is not a claim about WGSL; it says what one driver
  did on one run, on these functions and inputs. Supporting it, tested: the Rust functions of the
  original and of the let-split version return the same bits on every input of section 5.2, and
  agree with the Lean values (`F32Program.eval`) on the visible set; and the controls C2, C4, C5
  of section 7 and F2 (section 3.6) give their expected results.
- **H4 (cost; kernel-decided counts, time not measured).** For each of the sixteen functions, the
  lowered WGSL of the let-split version has the same number of `+`, `-`, `*`, `/`, `sqrt`,
  `trunc`, `floor`, `select`, conversions and negations as the original's (kernel-decided counts of
  `Wgsl.Expr` nodes over the `let`s and the result), and only more `let` declarations, as many as
  section 3.2 binds. **Time is not measured**, on the CPU or the GPU: no claim is made that the
  let-split version is not slower. Reason: a `let` in Rust and in WGSL names a value and adds no
  operation, so the counts are the stated proxy; whether a compiler turns them into the same code
  is not checked.

What every hypothesis rests on besides its proof or test is **assumed**, as elsewhere in the
repository: the Rust and WGSL AST semantics agree with rustc and WGSL implementations on the
emitted subset; the printers print the ASTs; Rust's `f32` `+`, `−`, `·`, `/` are binary32 with
round-to-nearest-even and are not reassociated by rustc at the pinned toolchain.

## 5. The observation on lavapipe, fixed in advance

### 5.1 Functions run

Each function is run in two versions, the original `O` (`p.toWgsl name`) and the let-split `S`
(`p.letSplit.toWgsl name`), each in a shader module of its own with one compute entry that reads
the parameters of one item from a storage buffer and writes the one `f32` result, in separate
dispatches, so that the driver never compiles `O` and `S` together.

- Decision functions: F1, F2, F3, F4 (section 3.6).
- Application functions: `dekker_two_prod_err`, `log_f32`, `sin_f32`, `cos_f32`, `rings_f32` (the
  exposed ones), and `fast_two_sum_err` (no chain; `S` is `O`, control C1).
- Control C5 (section 7): a copy of `S` of F1 with a changed literal.

### 5.2 Inputs

All inputs are binary32 values exact in their decimal or binary form; the same inputs for `O` and
`S`.

- **Visible set V.** (i) The inputs of wgsl-reassociation's search
  (`records/control-search.json:1`): C1's `r` for F2 and F3, C2's `(l, a, b)` for F4, C5's
  `(a, b)` for `fast_two_sum_err`. (ii) For each decision function, the first 64 draws of a search
  by the same method (xorshift32 (13, 17, 5), seed `0x2545F491`, each parameter in `[1, 2)` as
  `0x3F800000 | (w & 0x7FFFFF)`, at most `2^20` draws), written in this experiment
  (`Search.lean`), on which two admitted values differ under `rne`: the tree's and, for F1,
  `(rl*(rl*k1))*rl − (rm*(rm*k2))*rm` (the issue's observed order); F2, `r*(r*r)`; F3,
  `(r*(r*k))*r`; F4, `l + (a*k1 + b*k2)`. If fewer than 64 are found, those found are used and the
  number is recorded. A reassociation to the searched order is visible in the bits on every input
  of V (ii) by construction. For F2, V (ii) is empty (section 3.6), and on its input of V (i) the
  two orders give the same bits.
- **Grid G**, `2^21` points per function. Decision functions, in `[0, 1)`: one parameter,
  `i · 2^-21` for `0 ≤ i < 2^21`; two, `(i · 2^-10, j · 2^-11)` for `i < 2^10`, `j < 2^11`; three,
  `(i · 2^-7, j · 2^-7, k · 2^-7)` for `i, j, k < 2^7`. Application functions, in `[1, 2)`: one
  parameter, `1 + i · 2^-21`; two (`fast_two_sum_err`, `dekker_two_prod_err`),
  `(1 + i · 2^-10, 1 + j · 2^-11)`.
- **Random set R**, `2^20` items per function: the same xorshift32 generator and seed, each
  parameter in `[1, 2)`, drawn in parameter order.

### 5.3 What is compared

For each function, version and input: the GPU result word against the CPU's tree value, the
result of the Rust function printed from the original `F32Program` (`toRust`), compiled with the
pinned `rustc` 1.97.1 in release mode into the run program. The Rust function printed from the
let-split program is compiled too and must give the same bits on every input (H3, tested). The
comparison is bit equality up to NaN (`scripts/f32_results.rs`), as the other `f32` runs of
`gpu-conformance` use (`experiments/gpu-conformance/README.md:51`). Inputs whose CPU value is a
NaN, an infinity or a subnormal are run but not compared, and counted (WGSL's Finite Math
Assumption and flushing make them indeterminate, `Evidentc/Target/Wgsl.lean:284-291`); a
difference only in the sign of a zero is counted apart and is not a difference. Per function,
version and set, the run prints: items, compared, excluded, differing (`D`), differing and
admitted (`D^A`, section 3.7, decision functions and `fast_two_sum_err` only), differing and not
admitted, and the number of inputs where the `S` result differs from the `O` result.

### 5.4 Decision rule

Per decision function `F`, over the union of V, G and R, with `D^A_O` the inputs where the GPU
result of `O` differs from the tree's value in an admitted way (section 3.7), and `N = 100`:

On the CPU, for each input, the **contraction candidates** of `F` are computed by `decide.rs`: the
values of `F` with each product fused into the `-` or `+` it feeds (that product and that `-` or
`+` rounded once, as a fused multiply-add), for every combination of fused and not fused products.
`D^A_O` likewise excludes the inputs where the GPU result of `O` is a contraction candidate; those
form `D^C_O`, counted and recorded apart. `D^A_S` is the set of inputs where the GPU result of `S` is in `A(F) \ {tree's value}` and is not
among the contraction candidates; `D^C_S` the set where it differs from the tree's value and is a
contraction candidate. Both are counted and recorded separately, with the number of inputs of
`D^A_O` on which the GPU result of `S` equals that of `O`, so that every rule below is decided
from the record.

1. **"Not a barrier" on this run** if (a) `|D^A_S| ≥ N`, or (b) `|D^A_O| ≥ N`, `D^A_S` is not
   empty, and the GPU result of `S` equals the GPU result of `O` on every input of `D^A_O`.
   Values in `D^C_S` never count toward it.
2. Otherwise, **"inconclusive: mixed"** if `D^A_S` is not empty (some, but too few, differences
   of `S` in the same way as an admitted reassociation).
3. Otherwise, **"the let is a barrier" on this run** if `|D^A_O| ≥ N` (the test has power) and the
   GPU result of `S` equals the tree's value on every input of `D^A_O`.
4. Otherwise, **"inconclusive"**, in two further recorded kinds: "no power" if `|D^A_O| < N` (the
   original is not, or too rarely, reassociated, so nothing is concluded); "other differences" if
   there is power but `S` differs from the tree's value on some input of `D^A_O` (then only in
   ways outside `D^A_S`: not in `A(F)`, or a contraction candidate).

Each verdict is recorded with its counts; there is no verdict over all functions. F1 is the
headline function, the issue's expression; F3 is its single-chain form; F2's verdict is
"inconclusive: no power" by construction (section 3.6), and it is a control. For the application
functions, which have `let`s of their own and chains too long for a practical `A`, no verdict is
computed: the run reports, per function, `D_O`, `D_S` and the number of inputs where `S`'s result
equals `O`'s differing result, as a description, not a verdict. Whichever verdict F1 and F3 get,
it is recorded in the same form, and both outcomes are written up in `README.md` with the same
detail (section 6).

### 5.5 Where it runs

In `experiments/gpu-conformance`, as the other `f32` runs: a program `src/bin/let_barrier.rs`
(cargo feature `let-barrier`), a script `run-let-barrier.sh` that sets lavapipe as `run.sh` does,
runs the controls of section 7 and the observation, writes `out/let-barrier-record.json`
(`record.sh`) and fails unless it equals the committed `records/let-barrier.json`, the date apart,
and a section of `experiments/gpu-conformance/README.md`. Unlike the runs of two-sum and float-float,
it runs in CI, and the workflow is not changed: `run-let-barrier.sh` is called from the existing
`experiments/gpu-conformance/run.sh`, which the `gpu-conformance` workflow already runs
(`.github/workflows/gpu-conformance.yml:74-75`), at the place where `run.sh` calls the u32 step
of scalar-params, generating its output with `lake exe generate` (`run.sh:173-217`), and
`run-storage.sh` (`run.sh:219-220`); the script generates this experiment's output with
`lake exe generate` in the same way. If a change to the workflow turns out to be needed, it is a
separate pull request needing the maintainer's own approval, not mixed with placement
(`docs/placement-policy.md:220`). Before the first run in CI, whether the builds of
wgsl-reassociation's five dependencies (section 2) fit the workflow's timeout of 60 minutes
(`.github/workflows/gpu-conformance.yml:46`), with the job's other steps, is measured first and
recorded. The script exits nonzero on a setup error, a failed control or a record that differs;
not on a verdict, since every verdict is an outcome to record. When the driver changes, the
record is regenerated as for the other records (`README.md:55`).

**Stages, fixed in advance.** The run is made in two stages. First, "measure `O` on CI first":
only `O` of F1–F4 is run, and its counts (section 5.3) and `|D^A_O|` are recorded. Then `S`, the
application functions and C5 are run. If `|D^A_O| < N` for both F1 and F3 in the first stage,
the GPU part stops there: each of F1–F4 is recorded "inconclusive: no power" if its
`|D^A_O| < N`, and "inconclusive: not run" otherwise; C5 and the application functions are
recorded "not run", and `let_barrier_controls` then states C2 and C4 only. The record says so.

## 6. Predictions (made now)

The reasoning, from what the repository records. On lavapipe 25.2.8, a rewrite through `-` crossed
the `let` of `s` in FastTwoSum (section 2), and a bit cast round trip of every `let` did not stop
the rewrites of float-float; only a value the compiler cannot know (a zero read from a buffer) did.
Reasoned, not checked in the repository: naga translates a WGSL `let` into an SSA value, not a
store, and lavapipe's compilers (NIR, then LLVM) work on SSA values, so the let-split and the
original WGSL reach the optimizer as the same graph of operations, and a rule that regroups one
regroups the other. Against this, CI's driver is Mesa 26.2.4 with LLVM 22.1.2, not the 25.2.8 of
the issue, and whether it still reassociates the issue's products is not recorded anywhere.
Behaviour does change between these driver versions: in posterize-f32, the flushing of
subnormals appeared with Mesa 26.2.4, while with 25.2.8 every value agreed
(`experiments/posterize-f32/README.md:227`, `:234-237`).

- **Prediction (made now), F1: "not a barrier".** More precisely, the GPU result of `S` has the
  bits of the GPU result of `O` on every input of V, G and R. **Missed** if F1's verdict is
  "barrier", or "inconclusive" of any kind. Should the verdict be "barrier", it is recorded and
  written up as fully as this one: the counts, the inputs of `D^A_O`, and the statement scoped to
  this driver, this run, F1 and these inputs.
- **Prediction (made now), power for F1.** `|D^A_O| ≥ N`, and on G between 20% and 80% of the
  compared inputs differ in an admitted way, every difference of `O` being admitted. **Missed** if
  `|D^A_O| < N` (then F1 is "inconclusive: no power"); the fraction outside 20–80%, or a
  difference that is not admitted, is a miss of the second part.
- **Prediction (made now), F3: as F1** ("not a barrier", `S` with the bits of `O` everywhere,
  power). Missed as for F1.
- **Prediction (made now), F4: "inconclusive: no power"**, as in #443, where it agreed with the
  order written on every point. Missed if it has power; its verdict is then recorded as for F1.
- F2, the issue's second row, which also agreed with the order written in #443: no prediction.
  It is run as a control: its verdict is "inconclusive: no power" by construction (section 3.6),
  and any other verdict means that the classifier or the decision rule is wrong (section 8).
- **Prediction (made now), `fast_two_sum_err`:** differences from the tree's value on inputs whose
  tree value is nonzero, where the GPU value is 0, none admitted (`A` is the tree's value
  alone), as on 25.2.8; **missed** if there are none (the rewrite through `-` is gone on this driver). Either way none may be
  classified admitted (by definition, since A is the tree's value alone; C4 checks the
  classifier on its input).
- **Prediction (made now), `dekker_two_prod_err`:** no difference from the tree's value outside
  NaN results, as on 25.2.8 (`experiments/gpu-conformance/README.md:224`). Missed if any.
- `log_f32`, `sin_f32`, `cos_f32`, `rings_f32`: no prediction; no run of them on a GPU is recorded
  in the repository.
- **Prediction (made now), H2 and H4:** every statement as stated; `fnExposedInlined` of the
  let-split version equal to that of the original on all sixteen; the guard passes on the nine
  whose core binds a `let`, and `letSplit` returns the program itself on the seven others (C1);
  F1 binds 4 `let`s, F2 1, F3 2, F4 1, the seven unexposed application functions 0.

A missed prediction is recorded, not hidden; no function, input or threshold is changed after a
run to make a prediction hold.

## 7. Controls

Kernel-decided, in `WgslLetBarrier/Controls.lean` (H2):

- **C1 (no chain, unchanged).** For each of the seven unexposed functions of `examined`
  (`fast_two_sum_err`, `two_sum_err`, `posterize`, `floor_of`, `fract_of`, `rayleigh`, `exp_f32`):
  `p.letSplit = p`, and so its WGSL is unchanged. On the GPU, `fast_two_sum_err` is run as both
  versions (section 5.1).
- **C3 (a mutant that drops a `let`).** `letSplitDrop`, the core with the first binding it would
  make left in place (the grouping not bound, its use not replaced): on F1,
  `fnExposed ((letSplitDrop F1).toWgsl name) = true`, so the check of H2 fails on it. The mutant
  keeps the value, so it is caught by exposure, not by bits.

Tested, in `check.sh` (CPU) and `run-let-barrier.sh` (both):

- **C2 (a deliberately reassociated CPU reference).** A Rust function computing F1 in the issue's
  observed order, `(rl*(rl*k1))*rl − (rm*(rm*k2))*rm`, written by hand, is put through the
  comparison of section 5.3 in place of a GPU result. (a) It must differ from the tree's value on
  every input of V (by construction) and on at least `N` inputs of V and G together, and every
  difference must be classified admitted: the comparison detects a reassociation. (b) The decision
  rule must give "barrier" when fed `O :=` this reference and `S :=` the tree's values; "not a
  barrier" for `O := S :=` this reference; "inconclusive: mixed" for `O :=` this reference and
  `S :=` this reference on the first input of V only and the tree's values elsewhere;
  "inconclusive: no power" for `O := S :=` the tree's values. Four of the five outcomes are thus
  shown reachable; "other differences" is not. F2's "inconclusive: no power", which holds by
  construction (section 3.6), adds no outcome to these.
- **C4 (the classifier).** The enumerator of section 3.7 must give, for F3 at
  `r = 0x3f974626`, both `0x3e29079b` and `0x3e29079c` (wgsl-reassociation's C1,
  `records/control-search.json:1`); and for `fast_two_sum_err` at
  `(a, b) = (0x3fa4b63a, 0x3f9a74ab)` the set `{0x34000000}` (with `(a+b)−a = 0x3f9a74aa`), so
  that `0x00000000`, the value under `(a + b) − a ↦ b`, is classified not admitted
  (wgsl-reassociation's C5, `records/control-search.json:1`).
- **C5 (the GPU comparison detects a changed result).** In `run-let-barrier.sh` only: a copy of the
  printed `S` of F1 with `4.0767416621` changed to `4.0768416621` must give differences from the
  tree's value on inputs of every set, not admitted, and must not yield the verdict "barrier".

## 8. What would refute

- **H1**: no proof of a statement as written, or a decided counterexample (a program and arguments
  on which `letSplit` changes the value, or a checked program whose split is not checked). The
  definitions are not changed to make a proof go through without recording a deviation.
- **H2**: one of the sixteen functions whose lowered let-split version is exposed, or whose
  original's exposure differs from wgsl-reassociation's record, or part (a) or (b) of section 3.5
  that does not hold. Part (b) not decidable within 4 GiB makes H2 `unknown` for that function
  (section 3.5), not refuted.
- **H3**: H3 is an observation, and neither verdict refutes it. What invalidates the run, so that
  no verdict is recorded from it until fixed: the Rust functions of `O` and `S` differing on an
  input, the Rust and the Lean values differing on V, or a control C2, C4, C5 or F2 (section 6)
  not giving its expected result. A prediction of section 6 that is missed is recorded as missed.
- **H4**: a count that differs between the original and the let-split version.

## 9. Design, modules and placement

- A new experiment `experiments/wgsl-let-barrier` (library `WgslLetBarrier`): Lean core,
  evident-std, evidentc, and wgsl-reassociation by path (for `exposed`, `fnExposed`,
  `fnExposedInlined`, `examined`, and through it the four experiments it requires). No mathlib.
  `WgslLetBarrier/LetSplit.lean` imports evidentc modules only, so that the transformation can be
  moved without the rest.
- Modules, by hypothesis (fixed now; section 12 counts by this list):
  - H1: `WgslLetBarrier/LetSplit.lean` (sections 3.2–3.4 and the theorems of H1);
  - H2: `WgslLetBarrier/Functions.lean` (F1–F4 and the twelve programs with their correspondence
    to `examined`), `WgslLetBarrier/Exposure.lean` (H2's statements), `WgslLetBarrier/Controls.lean`
    (C1, C3);
  - H3: `Main.lean` (the generator: the WGSL of `O` and `S` of the ten functions run, the Rust of
    both, the inputs of V, the Lean values on V, and the manifest) and `Search.lean` (the search of
    section 5.2);
  - H4: `WgslLetBarrier/Cost.lean`;
  - every hypothesis: the root module `WgslLetBarrier.lean`;
  - not Lean: `decide.rs` (the enumerator, the comparison and the decision rule, hand-written, no
    crates; included by both programs below), `check_cpu.rs` (the CPU checks of H3 and C2, C4, run
    by `check.sh`), and in `experiments/gpu-conformance`, `src/bin/let_barrier.rs` and
    `run-let-barrier.sh`; `check.sh`; not counted: `Axioms.lean`, `lakefile.toml`.
- `check.sh` builds, searches for `native_decide`, runs the shared axiom check (allowed: `propext`,
  `Classical.choice`, `Quot.sound`), runs the generator and the search and compares the search with
  `records/search.json`, compiles and runs `check_cpu.rs` with the pinned `rustc`, validates the
  printed WGSL with `naga`, and runs every Lean process, the package's `lake build` included, under
  the memory bound of 4 GiB (`ulimit -v`). It does not use a GPU.
- **Placement: proposed, not decided**, by `docs/placement-policy.md`. The package requires
  wgsl-reassociation, an experiment, which requires four more. The dependency closure of a unit
  starts from the Lake requirements of its experiment's package (`docs/placement-policy.md:281`),
  and `core.dependency-closure` forbids another experiment beside the own package of a shared core
  (`:58`, `:80-81`, `:310`). So no unit of this package can be eligible for `evidentc-core`, even
  one of `LetSplit.lean` alone, which imports only evidentc. Proposed: one unit,
  `wgsl-let-barrier/package`, for `retain`: the record of the question, the transformation, its
  proofs and the observation, whichever verdict it gets. Placing a result into `retain` stays the
  maintainer's decision (`docs/placement-policy.md:224-229`). Moving the transformation into a
  package that requires only evidentc, so that it could be proposed for `evidentc-core`, is left to
  later work; whether to propose that at all is better judged after H3, since the only driver
  observed is the one where a barrier would have to show.

## 10. Claims and status (planned)

The manifest's statuses are proven, tested, assumed, unknown and refuted, with no "observed"
(`experiments/f32-maxnum/README.md:314-316` (a7ae8b5)). An observation is therefore written **tested**,
with the evidence text saying what was observed and on what scope, as two precedents do:
`f32_max_zero_observed` of `experiments/f32-maxnum` at a7ae8b5 ("an observation, written tested
since the manifest has no status observed", `experiments/f32-maxnum/Main.lean:51` (a7ae8b5);
`experiments/f32-maxnum/README.md:314-317` (a7ae8b5)), and two-sum's `gpu_dekker_lavapipe`, a
run on lavapipe recorded tested with the record and the date of its run
(`experiments/two-sum/Main.lean:189`, `experiments/two-sum/tested-claims.txt:17`, `:27-30`).
`let_barrier_lavapipe` is tested with the scope: this driver (the record's
`mesa-vulkan-drivers`, adapter), this run, F1–F4 and the listed inputs; not a claim about WGSL
nor another driver. That a `let` is a barrier in WGSL is not claimed (decision (c)).
wgsl-reassociation
records the lavapipe observation of #443 as cited, not as a claim of its manifest
(`experiments/wgsl-reassociation/PREREGISTRATION.md:257`); this experiment makes its own
run, so it states one.

| Claim | Planned status | Basis |
|---|---|---|
| `let_split_value` (H1: `letSplit_evalWith`, `letSplit_eval`, `letSplit_checked`, `letSplit_toWgsl?_eval`, `letSplit_toRust?_eval`) | proven | Lean theorems, every interface; the lowering parts by the existing theorems |
| `let_split_unexposed` (H2) | proven | kernel-decided, on the sixteen functions only |
| `let_split_controls` (C1, C3) | proven | kernel-decided |
| `let_split_counts` (H4) | proven | kernel-decided, on the sixteen functions only |
| `let_split_cpu_bits` (H3: Rust `O` = Rust `S` on V, G, R; Rust = Lean on V) | tested | `check.sh` and `run-let-barrier.sh`, pinned `rustc`, one machine |
| `let_barrier_controls` (C2, C4, C5) | tested | `check.sh` and `run-let-barrier.sh`, recorded |
| `let_barrier_lavapipe` (H3: the verdicts of F1–F4 and the counts of the others) | tested | an observation of one run on CI's lavapipe, its driver and versions in `experiments/gpu-conformance/records/let-barrier.json`; scope: this driver (record's mesa-vulkan-drivers, adapter), this run, F1–F4 and the listed inputs; not a claim about WGSL nor another driver (decision (c)) |
| time of the let-split version | not claimed | not measured (H4) |
| a `let` is a barrier to reassociation in WGSL | not claimed | decision (c); no verbatim § 15.7.5 in the repository |
| the AST semantics and printers match rustc and WGSL implementations; Rust `f32` is binary32 RNE without reassociation | assumed | as elsewhere in the repository |

`scripts/tested-claims.py` checks that each tested claim states what the check observed; the
evidence of `let_barrier_lavapipe` names the record and the date of its run, as other experiments
name theirs (`experiments/gpu-conformance/README.md:55`). This experiment's `tested-claims.txt`
gets `record lavapipe ../gpu-conformance/records/let-barrier.json` and rules for this claim (the
date of the run, the package `mesa-vulkan-drivers`, the adapter, the verdicts and counts), as
two-sum's has for `gpu_dekker_lavapipe` (`experiments/two-sum/tested-claims.txt:17`, `:27-30`).

## 11. Mapping to #443

- Items 1 and 2 ("the WGSL semantics admits the rewrites WGSL allows", "a bound, or a manifest
  marking exposed functions") are wgsl-reassociation's, answered there, and not touched here.
- Item 3, "Optionally, a lowering that keeps the order on drivers that honour it, with the
  conditions stated", read in its three parts:
  - "a lowering": `letSplit` followed by the existing checked lowering, with the value kept over
    every interface (H1) and no exposed chain left in the printed WGSL (H2), by construction:
    `fnExposed` counts a `let`-bound name as a term, so H2 says nothing about whether any
    implementation keeps the order; `fnExposedInlined` stays as the original's;
  - "that keeps the order on drivers that honour it": which drivers honour a `let` is what the
    repository cannot state as a claim (decision (c)); H3 observes one driver, CI's lavapipe, on
    one run;
  - "with the conditions stated": the conditions are those of H1–H3 as recorded: the transformation
    is proven; the absence of chains is decided on the listed functions; and whether the order is
    kept is observed for one driver, functions and inputs, and assumed nowhere else.

  If F1's verdict is "barrier", item 3 is met for that driver only, as an observation. If it is
  "not a barrier", the `let` lowering does not keep the order on CI's lavapipe, and item 3 stays
  open: decision (a) excludes the driver-specific means that might. If it is "inconclusive", item
  3 is not judged. In no case does this experiment close #443; it reports, and the maintainer
  decides.

## 12. Stopping rule

**Counting convention.** Counted: the physical lines (comments and blank lines included) of the
`.lean` files written for this experiment, except `Axioms.lean` and `lakefile.toml`.

1. Each hypothesis counts only the lines of the modules written for it, as listed in section 9.
2. A hypothesis does not count the modules it imports, whether of this experiment or of any other
   package (wgsl-reassociation and evidentc included).
3. The root module `WgslLetBarrier.lean` counts toward every hypothesis by its own lines only; its
   imports are not followed.
4. A module serves the hypotheses whose statements or proofs it holds; being imported, or having
   a definition used, does not make it serve the importer. A module that serves two or more
   hypotheses counts in full toward each. In the list of section 9, every module serves one
   hypothesis; `Main.lean` serves H3, and its manifest, which lists the claims of every
   hypothesis, does not make it serve H1, H2 or H4.
5. A definition goes in the module of the first hypothesis, in the order H1–H4, that uses it. If
   that rule is broken, the whole file that holds the definition counts toward every hypothesis
   that uses anything in it. This rule overrides rule 2.
6. Lines are counted and logged in `README.md` when each module is first written, before the next
   module is started, not after the build.

No reading is chosen by the size of its count. A case that this convention does not cover, or
that it allows more than one reading of, is recorded in `README.md` as a departure, with the count
under each reading the case allows, and the hypothesis is recorded `unknown` if any of those counts
passes its cap.

**Caps** (each includes the root module's own lines). Lean: H1 400 (`LetSplit.lean`); H2 300
(`Functions.lean`, `Exposure.lean`, `Controls.lean`); H3 350 (`Main.lean`, `Search.lean`); H4 120
(`Cost.lean`). Guide about 800 Lean lines in all; package cap 1600 Lean lines, twice the guide.
The package cap binds the whole; the hypothesis caps are not meant to be reached together. Not
Lean: `decide.rs` 250 lines, `check_cpu.rs` 200, `src/bin/let_barrier.rs` 300,
`run-let-barrier.sh` 120. Any Lean process needing more than 4 GiB, the package's `lake build`
included, is a cap too.

**At a cap.** Work on that hypothesis stops at once; its statement stays as written and is recorded
`unknown`; what is proven or tested of it is reported. A hypothesis that depends on it (H2 and H4
on H1; H3 on H1 and H2, whose let-split functions it runs) is stated with the unknown one as an
explicit premise, or recorded `unknown` with it. At a cap of a script, the hypothesis it serves
(H3 for all four) stops in the same way. At the package cap, the remaining hypotheses are recorded
"not done". Neither a cap nor the counting reading is changed after the work starts or after any
result is seen.

## 13. Not checked

- What WGSL allows across a `let` (decision (c)); the repository has no verbatim § 15.7.5.
- Any driver but CI's lavapipe at the version of the run, any GPU hardware, any other version of
  wgpu or naga; the issue's driver, Mesa 25.2.8, is not run again.
- The SPIR-V that naga produces for `O` and `S`, and where in the driver a reassociation happens:
  the reasoning of section 6 about SSA values is not checked.
- Fusion, rewrites through `-` and `/`, and constant folding, except as they show up as
  differences that are not admitted (counted, not explained).
- A general theorem that `fnExposed` is false after `letSplit` for every checked program; the
  functions outside section 3.6, the experiments that require mathlib among them.
- The time of the let-split version on any machine (H4).
- NaN payloads, and inputs whose CPU value is a NaN, an infinity or a subnormal (counted, not
  compared).

## 14. Records

- `README.md`: the line counts per module, logged as each module is first written (section 12);
  the results against each hypothesis and prediction; every departure; the verdicts of F1–F4 and
  the counts of the other functions, whichever they are.
- `records/build.json`: one run of `check.sh`'s build from a state with no build output, committed
  once (wall time, peak resident set size and its method, exit code, toolchain, CPU, date,
  revision). `check.sh` writes its own measurements to `out/`, which is not tracked.
- `records/search.json`: the visible set V as the search found it (generator, seed, draws, the
  inputs and both values for each), compared by `check.sh` on every run.
- `records/cpu-check.json`: the CPU checks of H3 and the results of C2 and C4.
- `experiments/gpu-conformance/records/let-barrier.json`: per function, version and set, the
  counts of section 5.3; the verdicts of section 5.4 with `|D^A_O|`, `|D^A_S|`, `|D^C_O|`, `|D^C_S|` and the
  number of inputs of `D^A_O` where `S` equals `O`; the stage reached (section 5.5); for F1, the
  first 16 inputs of `D^A_O` with the GPU results of `O` and `S` and the tree's value; the results of C2, C4 and
  C5; and the platform as `record.sh` writes it (date, host, `rustc`, the packages
  `mesa-vulkan-drivers` and `libvulkan1`, the adapter and driver, the wgpu and wesl versions).
  Compared on every CI run, the date apart.
