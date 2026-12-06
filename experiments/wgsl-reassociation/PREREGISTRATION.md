# wgsl-reassociation: pre-registration

This document was written before any definition, proof or check of the experiment. It fixes the
question, the design, the hypotheses, the negative controls, the acceptance conditions, the
stopping rule and what would refute each hypothesis, so that the results in `README.md` can be
read against it. It is not updated as the work changes; a later deviation is recorded in
`README.md` with its reason.

## 1. Question

The `f32` semantics of the WGSL AST, `Evidentc.Wgsl.F32FnDef.evalF32`, is a function of the tree:
every operation is evaluated as written and rounded once by the interface `ops`. WGSL lets an
implementation reorder operations (§ 15.7.5), so a WGSL implementation computes one of a set of
values. Issue #443 reports a software Vulkan driver that evaluates `((r * r) * r) * k`, with `k` a
literal, as `(r * (r * k)) * r`, so that the generated WGSL of a function made of such products
differs from the generated Rust on a large share of inputs, while expressions without such a chain
agree bit for bit.

1. Is there a relational semantics `Admits` of the `f32` WGSL AST, closed under a stated set of
   reorderings that § 15.7.5 permits, each operation still rounded once in `Binary32.rne`, that
   contains the tree's value?
2. Is there a decidable predicate `exposed` such that every expression that is not exposed has
   exactly one admitted value, the tree's?
3. Which of the generated WGSL functions of this repository's experiments are exposed?

## 2. The text of § 15.7.5

Read for this document from the W3C Candidate Recommendation Draft of 28 November 2026,
<https://www.w3.org/TR/2026/CRD-WGSL-20261128/> (the version that `Evidentc.Wgsl` and
`docs/transcendentals.md` cite), § 15.7.5 Reassociation and Fusion, verbatim:

> Reassociation is the reordering of operations in an expression such that the answer is the
> same if computed exactly. For example:
>
> - (a + b) + c reassociates to a + (b + c)
> - (a - b) + c reassociates to (a + c) - b
> - (a * b) / c reassociates to (a / c) * b
>
> However, the result may not be the same when computed in floating point. The reassociated
> result may be inaccurate due to approximation, or may trigger an overflow or NaN when computing
> intermediate results.
>
> An implementation may reassociate operations.
>
> An implementation may fuse operations if the transformed expression is at least as accurate as
> the original formulation. For example, some fused multiply-add implementations can be more
> accurate than performing a multiply followed by an addition.

§ 15.7.4 adds that an expression an accuracy is inherited from is subject to reassociation and
fusion too.

**Adjustment to the plan.** The plan asked for a semantics closed under *exactly* the rewrites
§ 15.7.5 permits for `+` and `*`. The text does not give a list: it defines reassociation by a
property over the reals ("the answer is the same if computed exactly"), gives three examples, two
of them with `-` and `/`, and does not say whether a reordering may cross a `let` or whether it
includes rewrites that change the number of operations (distributivity). So the experiment does
not claim to model § 15.7.5 exactly. It fixes a rewrite set `R` (section 3.2) that the text
permits, an under-approximation, and a predicate `exposed` over `+`, `-`, `*` and `/` that is
deliberately wider than `R`. H2 is a theorem about `R`; what lies outside `R` is stated in
section 8.

## 3. Design fixed before the implementation

### 3.1 Placement and reuse

- New experiment `experiments/wgsl-reassociation`, a Lake package that requires evidentc at the
  repository root only (Lean v4.19.0, no mathlib, no other experiment). Nothing under
  `Evidentc/`, `std/` or another experiment changes. The phase that adds `check.sh` also adds the
  unit `governance/units/wgsl-reassociation/package.json`, proposed for `evidentc-core` (a
  relational semantics of a target AST); it is proposed, not placed.
- Reused unchanged: `Evidentc.Wgsl.Expr`, `F32FnDef`, `Expr.evalF32`, `bindParams`,
  `execStmts`, `execLets`, `F32FnDef.evalF32`, `F32FnDef.print`, `Binary32.rne`.
- Searched before writing: `Evidentc/` and `experiments/` (outside `.lake/`) for `reassoc`,
  `assoc`, `comm`, `ReflTransGen`. Found: negative controls that show a single reassociation
  changes a value (`Evidentc/Ir/F32Rewrite.lean`, the `#guard`s on `sum3`;
  `TwoSum.twoSumReassoc` and the controls `reassoc_fast_breaks`, `reassoc_two_breaks` of
  `experiments/two-sum`; `FloatFloat.reassoc_breaks`), and a relational semantics of rounding
  freedom over `*` and `/` (`Binary32Real.Expr.Allowed`, `AllowedLet.subst` in
  `experiments/binary32-real`, which needs mathlib). None defines a set of reordered trees, and
  no commutativity lemma of `Binary32.add` or `Binary32.mul` exists; those two are proven here.
  `Relation.ReflTransGen` is in mathlib, not in Lean core; a closure is defined here with the same
  shape and name convention.

### 3.2 Why the WGSL AST, and the relation

`Admits` is defined on `Evidentc.Wgsl.Expr`, not on `Evidentc.Ir.FExpr`. The permission is
WGSL's: the IR is shared with Rust, whose `f32` operations are assumed not to be reordered
(`rust_f32_is_ieee_binary32`), so a relation in the IR would describe one target with the other's
freedom. The WGSL AST is also what the driver receives, with its parentheses and `let`s, and the
existing lowering theorems (`Ir.FExpr.toWgsl_evalF32` and its siblings) connect IR programs to
it, so a claim about a generated function is made where the freedom is.

- **Parentheses** are removed first (`.paren a` becomes `a`); `evalF32` does not depend on them.
- **The rewrite set `R`**, each rule in both directions, at any position of the tree:
  - R1, commutation: `a + b ↔ b + a`, `a * b ↔ b * a`;
  - R2, association: `(a + b) + c ↔ a + (b + c)`, `(a * b) * c ↔ a * (b * c)`;
  - R3, the two other examples of the text: `(a - b) + c ↔ (a + c) - b`,
    `(a * b) / c ↔ (a / c) * b`.

  R1 is a reordering in the sense of the text (the exact answer is the same), though it is not
  among the examples.
- `Reorders e e'`: `e'` is reached from `e` by finitely many steps of `R`.
  `Admits ops env fenv e v :⇔ ∃ e', Reorders e e' ∧ e'.evalF32 ops env fenv = some v`. Each
  operation of `e'` is one application of `ops` (one rounding in `Binary32.rne`); the rounding
  direction is not opened (section 8). A rewrite that makes an operation with no variable operand
  (a const-expression, which `evalF32` gives no value) contributes no admitted value.
- **Functions.** `AdmitsFn ops f args v`: parameters bound and `u32` statements run as in
  `F32FnDef.evalF32`, then the result with every `let` inlined (each declaration substituted into
  the later ones and the result, in order) is admitted with value `v`. Inlining is chosen because
  the text says "in an expression" and does not say whether a `let` bounds it, while drivers
  compile to a form in which it does not; the reading with `let` as a barrier admits a subset of
  these values (as `Binary32Real.Expr.AllowedLet.subst` shows for rounding). It is defined for
  functions whose `let` names are distinct from each other and from the parameters; others have
  no admitted value and are reported as outside the subset.

### 3.3 Exposure

Two families: additive `{+, -}` and multiplicative `{*, /}`. For a `bin op a b` with `op` in a
family, its operand count is the sum of the counts of `a` and `b`, where a child that is, after
removing `paren` and `neg`, a `bin` of the same family contributes its own count, and any other
child contributes 1. `exposed e` is true when some node of `e`, at any depth (inside `sqrt`,
`floor`, `select` and the rest included), has an operand count of at least 3. `F32FnDef.exposed`
is `exposed` of the result with the `let`s inlined. `exposed` is a `Bool` computed by structural
recursion, so `decide` evaluates it.

It is wider than `R` on purpose: it counts `-` and `/`, and passes through `neg`, so that it also
flags chains where the text permits reorderings that `R` does not contain (`(a - b) - c` to
`a - (b + c)`). It flags no expression for a rewrite that changes the number of operations or
fuses them (section 8).

## 4. Hypotheses

- **H1 (the tree is admitted; proven).** For every `ops`, `env`, `fenv` and `e`: if
  `e.evalF32 ops env fenv = some v` then `Admits ops env fenv e v`. For every function in the
  subset of section 3.2: if `f.evalF32 ops args = some v` then `AdmitsFn ops f args v`; this needs
  the inlining lemma (`execLets` equals evaluation of the inlined result), proven here. With the
  existing lowering theorems, the IR value of a lowered program is admitted (a corollary, stated
  for `Ir.FExpr.toWgsl` only).
- **H2 (not exposed means one value; proven).** For every `env`, `fenv`, `e` with
  `exposed e = false`, and every `v`: `Admits Binary32.rne env fenv e v ↔
  e.evalF32 Binary32.rne env fenv = some v`, on all inputs (NaN, infinities, signed zeros and
  subnormals included); the same for `AdmitsFn` and `F32FnDef.exposed`. Expected proof: on a
  tree with no chain of three, no R2 or R3 step applies, R1 keeps the tree unexposed, and
  `Binary32.add x y = Binary32.add y x`, `Binary32.mul x y = Binary32.mul y x` for all 2^64 pairs
  (proven, not decided: the model's NaN result is the single `0x7FC00000`, so the equalities are
  bitwise). H2 is stated for `Binary32.rne`, and for any `ops` whose `add` and `mul` are
  commutative as a hypothesis.
- **H3 (the issue's shape has two values; kernel).** Let `T` be the WGSL AST of
  `((r * r) * r) * 3.0` and `S` that of `(r * (r * 3.0)) * r`, with `r` an `f32` parameter and
  `3.0` the literal `f32Lit 30 1` (an `f32` value exactly, so the literal's conversion, § 15.7.6,
  plays no part; not a power of two, so the product by it rounds). Proven: `Reorders T S` by an
  explicit sequence of R steps (R2, R2, R1), for all inputs. Decided by `decide +kernel`: for one
  stated `r`, `T` and `S` evaluate in `Binary32.rne` to two different stated bit patterns, so
  `Admits` holds for both. `r` is the first pattern from `0x3F800000` upward (`r` in `[1, 2)`)
  where they differ, found by a search that the theorem does not rely on. Prediction: found
  within the first 2^12 patterns. Bound fixed now: `k = 3.0` and `r` in `[1, 2)`; no other `k`
  replaces it.
- **H4 (the scan; tested, a count reported, not predicted).** A Lean executable of this package
  reads WGSL text, parses each `fn` whose return type is `f32` into an `F32FnDef` of the subset,
  accepts the parse only when `F32FnDef.print` of the result reproduces the function's text byte
  for byte, and applies `F32FnDef.exposed` (the same definition as H2). Parsing follows WGSL's
  precedence and left associativity, so the verdict is about the tree that WGSL reads from the
  text.
  - **Scanned:** the experiments whose Lean sources at commit `d59a135` (outside `.lake/`) mention
    `F32Program`, `F32FnDef`, `FExpr.toWgsl` or `F32Indexed`: assumed-ops, binary32-real,
    complex-pairs, derive-rayleigh, dimensioned-quantities, exp-f32, exp-realization-choice,
    exp-total, f32-neg-print, f32-transcendentals, fixed-point, float-float, forward-dual,
    ir-fuzz, metamorphic-relations, posterize-f32, scalar-params, storage-lowering, two-sum,
    vector-length, wave-grid. For each, after its own `check.sh` ran to completion at the
    recorded commit, every `*.wgsl` and `*.wesl` file under its `out/`, except files under a
    directory `mutants` and files whose name begins with `teeth` (deliberately wrong code).
    No other code is scanned; the function of issue #443 is not in this repository.
  - **Reported per function:** exposed, not exposed, or not parsed (an `f32` function outside the
    subset, such as a call of a built-in that the AST lacks, an indexed or array function, or a
    round-trip mismatch), with its name and file. Functions whose return type is not `f32` are
    counted and not classified; one of them may contain an exposed `f32` chain, which is
    unknown.
  - **Record:** the run is by hand, not in CI (it needs the outputs of other experiments), and
    writes `records/exposure.json`: the commit, each file's path and SHA-256, and each function's
    verdict and, if exposed, its first chain (family and operand count). `check.sh` verifies the
    claims against the committed record. An experiment whose `check.sh` fails or runs longer
    than 60 minutes is listed as not scanned, with the reason.
  - **Expected by construction (positive controls of the scan):** `exp_f32` of exp-f32 is exposed
    (`(x - k * ln2Hi) - k * ln2Lo`), and the TwoSum and FastTwoSum error functions of two-sum
    are exposed (`b - ((a + b) - a)` once `s` is inlined). If one is not, the scan is wrong.
- **H5 (a bound on admitted values of a chain of products): left out.** A bound such as
  `|v − tree| ≤ ((1+u)/(1−u))^(n−1) − 1` relative for `n` normal factors needs a real-number
  error bound of `Binary32.rne`, which exists only in `experiments/binary32-real` (mathlib). The
  plan requires evidentc only, and the bound would need the range conditions of that package.
  It is left out here rather than weakened later; it is a separate registration.

## 5. Negative controls

Each must be detected; one that is not fails the experiment.

1. **Exposure table (kernel, `decide`).** `exposed` is true on `(a * b) * c`, `a * (b * c)`,
   `(a - b) + c`, `(a * b) / c`, `a + -(b + c)`, `sqrt((a + b) + c) * d`, and on the function
   `let t: f32 = a * b; return t * c;`; false on `a * b`, `a * b + c * d`, `(a + b) * (c + d)`,
   `sqrt(a + b) + c`, `f32(n) * x`.
2. **Mutants of `exposed` violate H2 (kernel).** `exposedAddOnly` (the multiplicative family
   dropped) is false on `T`, and H3 gives two admitted values, so the statement of H2 for that
   mutant is refuted by a theorem. `exposedNoInline` (`let`s not inlined) is false on the
   function `let t: f32 = (r * r) * r; return t * 3.0;`, which has the same two admitted values
   as `T` at the same `r`.
3. **Scanner fixtures (in CI).** Hand-written WGSL files under `fixtures/`, inputs to the parser
   only: the cases of control 1 written as functions with the expected verdicts; a function
   calling `exp` (not parsed); a copy of an accepted function with one extra space (not parsed:
   the round trip fails). Every expected verdict must be met.
4. **Tested claims.** `scripts/tested-claims.py teeth`: the manifest with one count of H4 changed
   must fail verification.

## 6. What is proven, tested and assumed

| Statement | Kind |
|---|---|
| H1, H2, `Reorders T S`, controls 1 and 2 | proven (theorems listed in `Axioms.lean`) |
| H3's two different values | proven, `decide +kernel` at one stated `r` |
| `R` is permitted by § 15.7.5 | assumed, by reading the quoted text; R1 is not among its examples |
| A WGSL implementation computes a value of `Admits` | **not claimed**: `R` is a subset of what § 15.7.5 permits, and section 8 lists what else WGSL allows |
| The parser reads text as WGSL does | not proven; checked by the round trip through `F32FnDef.print` and by control 3 |
| H4 verdicts and counts | tested, for the recorded commit and files only |

## 7. Acceptance conditions

1. `lake build` checks every theorem of H1 to H3 and controls 1 and 2; `scripts/check-axioms.py`
   accepts `Axioms.lean` with `propext`, `Classical.choice` and `Quot.sound` only: no `sorry`,
   `native_decide`, `Lean.ofReduceBool` or new axiom.
2. Control 3 passes in `check.sh`; the H4 record exists and the claims match it; control 4
   passes; `python3 -I scripts/lint-experiments.py --strict .` reports no `E` finding.
3. Nothing outside `experiments/wgsl-reassociation/` changes except the one unit file.

## 8. What would refute, and the stopping rule

- **H1**: no proof of the inlining lemma for the subset; the expression-level part is then
  reported alone, and the function-level statement as unknown.
- **H2**: an unexposed expression with two admitted values in `Binary32.rne` (the counterexample
  is recorded as a refutation; `exposed` is not changed to absorb it), or a commutativity lemma that fails on some pair.
- **H3**: no `r` in `[1, 2)` where `T` and `S` differ at `k = 3.0`.
- **H4**: a positive control of the scan not exposed, or a fixture verdict not met.
- **Stopping rule.** Expected size: `Admits` and H1 about 150 lines, commutativity of `add` and
  `mul` about 150, H2 about 250, H3 and controls about 100, the parser about 300. If the Lean of
  H1 to H3 exceeds about 900 lines, or the parser about 500, the excess part stops: what is
  proven stays, the rest is recorded as unknown, and nothing is weakened to fit.

## 9. Not claimed

- **No GPU run** and no statement about any driver or hardware: which rewrites an implementation
  performs is not measured here; issue #443's observation is not repeated.
- **Fusion.** § 15.7.5 does cover it: an implementation may fuse operations when the result is at
  least as accurate, as a fused multiply-add of `a * b + c`. Fusion is not in `Admits` (its
  condition is a real-number accuracy comparison), so an unexposed `a * b + c` may still give
  another value on an implementation. "Not exposed" means one value under `R`, not one value on
  WGSL.
- **Other reorderings the text may permit** and `R` lacks: `a - (b + c)` to `(a - b) - c`
  (flagged by `exposed`), and rewrites that change the number of operations, such as
  distributivity (not flagged); whether the text covers the latter is not settled by it.
- **Other accuracy allowances of WGSL** (takakazu #73): rounding up or down, flushing of
  subnormals, the sign of zero, the Finite Math Assumption, the accuracy of division and of
  built-ins, the conversion of literals. `Admits` rounds every operation in `Binary32.rne`.
- Constant folding of a rewritten const-expression in `AbstractFloat`; the `u32`, indexed, array
  and in-place families; a bound on the size of the differences (H5); a lowering that avoids
  exposure.
