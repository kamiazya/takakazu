# wgsl-reassociation: pre-registration

This document was written before any definition, proof, script or code of the experiment it
describes, and is committed alone. It fixes the question, the definitions, the hypotheses, the
controls, what would refute each hypothesis, the stopping rule and the records, so that the
results in `README.md` can be read against it. It is not updated as the work changes; a later
deviation is recorded in `README.md` with its reason. The skeleton of the experiment
(`scripts/new-experiment.py wgsl-reassociation`) and its unit file
`governance/units/wgsl-reassociation/package.json` are created when the experiment is
implemented, not with this document.

Notation: `ops : Binary32Ops F` is a binary32 interface (`Evidentc/Target/Binary32.lean`);
`rne` is `Evidentc.Binary32.rne`. "The tree's value" is `Evidentc.Wgsl.Expr.evalF32 ops env fenv e`
(and `F32FnDef.evalF32` for a function). "Kernel-decided" means proven by `decide` or `rfl` in
the Lean kernel, without `Lean.ofReduceBool` (`native_decide`).

## 1. Question

Issue #443 ("WGSL lowering theorems evaluate the tree as written, but a WGSL implementation may
reassociate") reports an observation on one software Vulkan implementation (Mesa lavapipe
25.2.8, LLVM 20.1.2, through wgpu 30.0.2 and naga 30.0.2): generated WGSL that computes
`((r*r)*r)*k` for three values `r` and literals `k` and sums the products differed from the
generated Rust on 34–40% of 2097152 points, by up to 9.5e-7. The products with a literal agreed
with the order `(r*(r*k))*r`, not with a fused form; expressions without a chain of products
with a literal agreed bit for bit. The cause on the side of this repository: `evalF32` is a
function of the tree, so every lowering theorem (`Ir.FExpr.toWgsl_evalF32`,
`Ir.F32Program.toWgsl_evalF32`) speaks of one value, while a WGSL implementation may compute
one of a set of values.

This experiment answers items 1 and 2 of the issue's completion criteria, and nothing else:

1. a relational semantics of the WGSL `f32` AST that admits reassociation (and commutation) of
   `+` and `*`, so that a claim about WGSL output can say which evaluations it covers;
2. a decidable exposure predicate on WGSL expressions and generated functions, which says which
   functions contain a chain of three or more terms of one such operator, with a theorem for the
   functions it clears, applied to the WGSL functions the repository generates.

Out of scope: item 3 of the issue (a lowering that preserves the order on a real implementation),
any GPU or CPU measurement (the lavapipe result is cited from the issue, not re-measured), fusion,
the rounding latitude of WGSL, and any change to `Evidentc/`, `std/`, another experiment or
their output.

## 2. Searched before writing

- `Evidentc/Target/Wgsl.lean`: the `f32` AST (`Expr`, `BinOp`, `F32FnDef` with `lets` and
  `result`), `Expr.evalF32` (`.paren a` denotes `a`; `+ - * /` are given a value only when an
  operand reads a variable), `execLets`, `F32FnDef.evalF32`, and the module documentation,
  which lists where the AST's semantics differs from WGSL. On § 15.7.5 it says, as a paraphrase:
  "an implementation may reorder operations, as in `(a * b) / c` to `(a / c) * b`, and may fuse
  operations (such as `a * b + c` into one fused multiply-add) when the result is at least as
  accurate. The semantics evaluates the tree as written, rounding after every operation".
- `Evidentc/Ir/WgslLower.lean`: `toWgsl_evalF32` and its note that the theorems are about the
  AST's semantics, "an idealization of WGSL". `Ir.FExpr.powToWgsl` prints `x^n` as a tree of
  `*` with parenthesized operands, which is one source of product chains.
- `Evidentc/Target/Binary32.lean`: `Binary32Ops` (no negation in the interface), `addWith`,
  `mulWith` (a NaN operand gives the one NaN `nan`, so the definitions are symmetric on their
  face), `subWith` as `addWith rnd x (neg y)`.
- `experiments/two-sum/README.md` and `experiments/gpu-conformance/README.md` (records
  `records/two-sum.json`, `records/float-float.json`): on the same lavapipe setup the WGSL error
  terms of FastTwoSum and TwoSum returned `0` where the CPU did not, which is what the rewrite
  `(a + b) − a ↦ b` gives; claim `gpu_sum_relation_lavapipe` refuted. The likely cause named
  there (not confirmed) is an inexact algebraic rule of Mesa's NIR optimizer; WGSL allows the
  rewrite (§ 15.7.5). A guard through a run-time XOR removed the failures on that driver only.
- **No verbatim copy of § 15.7.5 exists in the repository.** Every mention is a paraphrase or a
  section number; `docs/division-by-constant.md` and `docs/transcendentals.md` state that their
  descriptions are paraphrases of the W3C Candidate Recommendation Draft of 28 November 2026.
  This document therefore quotes no specification text and relies on the paraphrase above; see
  the assumed claim `wgsl_reassociation_scope` (section 9).
- Issue #73 ("Generated f32 code has no bound on its error against the real-number model",
  closed): the repository has no file that names it. What exists on accuracy: `binary32-real`
  (`Expr.Allowed`: each occurrence of `*` and `/` may return any result an error model allows,
  `Expr.allowed_rel`, `allowed_error_on`; it has no `+`, and evaluates the tree as written);
  `derive-rayleigh` (`wgsl_error_model` assumed; "Reassociation and fusion (§ 15.7.5) … are not
  modelled"); `exp-f32` and `vector-length` (`gpu_tolerance_from_wgsl` unknown, derived by hand
  and assuming no reassociation of the reduction); `assumed-ops` (WGSL may "reassociate; no WGSL
  tolerance for the channel is derived"); `iterative-refinement` (no GPU code). None models
  reassociation. That closure of #73 covers WGSL reassociation is not claimed here.

## 3. Definitions fixed now

### 3.1 Chains

For `op ∈ {add, mul}` (`BinOp.add`, `BinOp.mul`) and an expression `e`, the terms of `e` under
`op` are:

- `terms op (.paren a) = terms op a`;
- `terms op (.bin op a b) = terms op a ++ terms op b` (the same `op`);
- `terms op e = [e]` otherwise.

Parentheses do not stop a chain: `((r*r)*r)*k` has the terms `[r, r, r, k]` under `mul`. Any
other node stops it: `-`, `/`, `select`, `sqrt`, `trunc`, `floor`, `f32(·)`, `bitcast`, a
variable (including a `let`-bound one) and a literal are terms. A node `.bin op a b` with
`op ∈ {add, mul}` is the root of a maximal chain when it is not itself, through parentheses, an
operand of a `.bin` with the same `op`. Its length is `(terms op node).length`, at least 2.

### 3.2 The relation `Admits`

`Admits ops env fenv e v` (value `v : F` is admitted for `e`) is an inductive relation:

- a variable, a literal, `f32(·)`, `bitcast<f32>(·)`: as `evalF32` (the same side conditions;
  no choice);
- `.paren a`: the values of `a`;
- `-`, `/`, `sqrt`, `trunc`, `floor`, `select`: the operation of `ops` applied to admitted
  values of the operands, with the side conditions of `evalF32` (an operand reads a variable);
- a node whose root `op` is `add` or `mul` (whether or not it is the root of a maximal chain):
  with `ts = terms op e`, some term reading a variable, and admitted values `vs` of the terms
  (one per term), `v` is admitted when `Combines (ops.op) vs v`.

`Combines f vs v` holds when `v` is the value of some full binary tree over some permutation of
`vs`, each inner node `f x y`: `Combines f [x] x`, and if `vs` is a permutation (`List.Perm`, Lean
core) of `as ++ bs` with `as`, `bs` non-empty, `Combines f as x` and `Combines f bs y`, then
`Combines f vs (f x y)`. So `Admits` allows **associativity and commutativity of `+` and of
`*`, within one maximal chain, across parentheses**. It does not allow:

- **fusion** (`a * b + c` as one fused multiply-add): excluded, though § 15.7.5 (paraphrase)
  allows it when at least as accurate; the issue observed no fusion;
- rewrites through `-` or `/`, such as `(a + b) − a ↦ b` (observed on lavapipe, section 2) or
  `(a * b) / c ↦ (a / c) * b` (the paraphrase's own example): `-` and `/` end a chain;
- reassociation across `let` declarations: a `let` is evaluated once (`execLets`), and its value
  is a term. Whether WGSL lets an implementation regroup across a `let` is not settled by any
  text in the repository; section 3.3 reports both readings;
- constant folding: a regrouped subtree with only literals is valued with `ops`, as at run
  time; WGSL would evaluate such a const-expression in `AbstractFloat` (§ 6.2.1, paraphrase)
  and convert it. Such values are not admitted, a known gap;
- the rounding latitude (round up or down per occurrence), flushing of subnormals, the sign of
  zero, the Finite Math Assumption, and the accuracy of `/` and `sqrt`: `Admits` is
  parameterized by one `ops` and is orthogonal to these, which stay as the AST's documentation
  lists them.

For a function, `FnAdmits ops f args v` runs the `u32` statements and binds the parameters as
`F32FnDef.evalF32` does, then each `let` binds one admitted value of its initializer, in order,
and `v` is an admitted value of the result.

### 3.3 Exposure

`exposed e : Bool` is true when some node of `e` is the root of a maximal chain of length at
least 3 (searched in every subexpression, including the operands of `select`, `sqrt` and the
other nodes). For a function, `F32FnDef.exposed f` is true when the result or some `let`
initializer is exposed. `F32FnDef.exposedInlined f` is the same predicate on the function with
every `let` variable replaced by its initializer (in parentheses), so that chains pass through
`let`s. Both are decidable (Bool functions on the AST). The generator also reports, per
function, the sorted list of maximal chain lengths with their operator, in each reading.

## 4. Hypotheses

- **H1 (the tree is admitted).** For every `ops`, `env`, `fenv`, `e` and `v`:
  `e.evalF32 ops env fenv = some v → Admits ops env fenv e v`, and
  `f.evalF32 ops args = some v → FnAdmits ops f args v`. Refuted if the proof fails for the
  definitions of section 3 as written.
- **H2 (unexposed means one value).** If `ops.add` and `ops.mul` are commutative (premise
  `Comm ops`) and `exposed e = false`, then `Admits ops env fenv e v ↔ e.evalF32 ops env fenv =
  some v`; the same for functions with `F32FnDef.exposed f = false`. Only this direction of the
  equivalence in the issue is attempted as a theorem. The converse (exposed implies that some
  input has two admitted values) is not a theorem and is expected to be false in general (for
  example `(x * 1.0) * 1.0`, see C7); it is shown on instances only (section 5).
- **H3 (`rne` is commutative).** `Comm Binary32.rne`: `add x y = add y x` and
  `mul x y = mul y x` for all 32-bit patterns `x`, `y`, so that H2 holds for `rne` without the
  premise. Expected from the symmetric definitions (`addWith`, `mulWith`, one NaN `nan`).
- **H4 (controls).** The kernel-decided facts of section 5 hold as stated.
- **H5 (application).** The exposure checker, run on every function of the list in section 6,
  gives the verdicts the generator prints, and an independent oracle (section 6) gives the same
  verdict and the same chain lengths on each function, in both readings. This is a tested claim
  about the listed functions at the tested revision, not a guarantee about other functions.

## 5. Negative controls (kernel-decided)

Each is a Lean theorem without `native_decide`; the concrete inputs (bit patterns) are found by a
search outside the proof at implementation time, written into the theorem, and decided there.
`Admits` witnesses are given by constructors; the inequality of two values is decided.

- **C1 (the issue's expression).** `e1 = ((r*r)*r)*k` with `k` a literal (`0.1`, `f32Lit 1 1`):
  `exposed e1 = true`, and for one concrete `r` the tree's value and the value of the order
  `(r*(r*k))*r` are both admitted under `rne` and differ.
- **C2 (sum of products with literals).** `e2 = (l + a*k1) + b*k2`: `exposed e2 = true` (a sum
  chain of 3 terms; the products have 2 terms each), and for one concrete input the tree's value
  and `l + (a*k1 + b*k2)` are admitted under `rne` and differ.
- **C3 (two-term product).** `a * b` and `a * 2.0` are not exposed, and by H2 and H3 each has
  exactly one admitted value under `rne` (an instance of the theorems, stated).
- **C4 (parentheses without a chain).** `(a + b) * (c + d)` is not exposed (three chains of
  length 2); `(a - b) - c` is not exposed (`-` is not a chain operator).
- **C5 (the observed rewrite is outside the model).** For one concrete `a`, `b` with
  `(a + b) − a ≠ b` under `rne`, the only value `Admits` gives `(a + b) - a` is the tree's: the
  model does not cover the lavapipe rewrite of `run-two-sum.sh`.
- **C6 (sum chain).** `(a + b) + c` is exposed, and on `a = 1`, `b = c = 2^-24` the values `1`
  (the tree) and `1 + 2^-23` (from `a + (b + c)`) are both admitted under `rne`.
- **C7 (exposure is not equivalence).** `(x * 1.0) * 1.0` is exposed, and on a fixed list of
  inputs (at least 8, including a subnormal, a NaN and an infinity) every value admitted under
  `rne` equals the tree's. This is evidence on those inputs only, not a theorem for all `x`.
- **C8 (`let` barrier).** The function `let t = a + b; return t + c;` has `exposed = false` and
  `exposedInlined = true`; nested: `sqrt((a * b) * c)` is exposed.

## 6. Application and oracle

The functions examined are the `F32FnDef`s that the generators of these experiments lower and
print, read from their Lean definitions: `two-sum`, `posterize-f32`, `f32-transcendentals`,
`heat-grid`, `scalar-params`, `storage-lowering`, `dimensioned-quantities`, and any program of
the shared library that lowers to WGSL (such as `Evidentc.Ir.Exp.program`). The package
requires each of those experiments by path. An experiment in that list that requires mathlib,
directly or through a dependency, is dropped and named in `README.md`. The experiments that
require mathlib (`float-float`, `exp-f32`, `vector-length`, `derive-rayleigh`, `complex-pairs`,
`wave-grid`, `log-domain`) are not examined: their verdicts stay unknown. Whether the list
covers every `f32` function those generators print is checked once at implementation, by
comparing the names with each experiment's `lake exe generate wesl` output; the result is
recorded, and if not done the claim says "the listed functions", not "every generated function".

The generator of this experiment (`lake exe generate exposure`) prints, per function, its name,
its source experiment, its WGSL text (`F32FnDef.print`), `exposed`, `exposedInlined` and the
chain lengths. The manifest (`lake exe generate manifest`) lists the claims of section 9 and,
per examined function, an `exposed` marker. No other experiment's output or manifest is changed.

**Oracle.** `check_exposure.py`, run with `python3 -I`, parses the printed WGSL text only: it
tokenizes the `let x: f32 = …;` and `return …;` lines, builds the tree with WGSL's precedence
(`*` and `/` above `+` and `-`, left associative), flattens `+` and `*` through parentheses, and
computes the two verdicts and the chain lengths from section 3 as written here, not from the
Lean code. `check.sh` fails on any difference. Oracle controls: the oracle must report the
expected verdicts on the printed text of C1, C2, C4, C6 and C8; and a mutated oracle that also
treats `-` as a chain operator must disagree with the generator on C4, so that a disagreement can
be observed.

## 7. Bound: decided now, out of scope

No bound on `|admitted − tree|` is attempted. `binary32-real` has per-operation relative error
lemmas (`mul_rel`, `Expr.allowed_rel`) that would bound every ordering of a product of `n` terms
on the normal range, but they need mathlib, which this package does not link (section 8); sums
have no relative bound under cancellation. The claim `reassociation_bound` is recorded
`unknown`, and a product-only bound is left to a separate experiment.

## 8. Design and placement

- A new experiment `experiments/wgsl-reassociation` (library `WgslReassociation`), Lean core,
  evident-std and evidentc only, plus the experiments of section 6 by path. No mathlib.
- Modules: `WgslReassociation/Admits.lean` (terms, `Combines`, `Admits`, `FnAdmits`, H1),
  `Exposure.lean` (`exposed`, `exposedInlined`, H2, H3), `Controls.lean` (H4),
  `Application.lean` and `Main.lean` (H5), `Axioms.lean` (`#print axioms` for every theorem of
  H1–H4). `check.sh` builds, searches for `native_decide`, runs the shared axiom check (allowed:
  `propext`, `Classical.choice`, `Quot.sound`), runs the generator and the oracle, and runs
  every Lean process under the shared memory bound of 4 GiB.
- Placement: one unit, `wgsl-reassociation/package`, in the one-file-per-unit form
  `governance/units/wgsl-reassociation/package.json`, **proposed for** `evidentc-core`
  (incubation), because a relational semantics of a target AST is shared compilation semantics
  that every model's WGSL claims rely on. The proposal is not a decision; the assessment follows
  `docs/placement-policy.md`.

## 9. Claims and status (planned)

| Claim | Planned status | Basis |
|---|---|---|
| `admits_tree` (H1) | proven | Lean theorem |
| `admits_unexposed_unique` (H2) | proven | Lean theorem, premise `Comm ops` |
| `rne_comm` (H3) | proven | Lean theorem |
| controls C1–C8 (H4) | proven | kernel-decided, on the stated inputs only |
| `exposure_application` (H5) | tested | generator against the oracle, listed functions, one revision |
| `wgsl_reassociation_scope` | assumed | every value `Admits` gives under an `ops` that WGSL allows is a value WGSL allows (reassociation and commutation of `+` and `*`, § 15.7.5, read from the paraphrase in `Evidentc/Target/Wgsl.lean`; no verbatim text in the repository) |
| WGSL allows only what `Admits` admits | not claimed | WGSL also allows fusion, rewrites through `-` and `/`, rounding latitude, possibly regrouping across `let`, and constant folding in `AbstractFloat` |
| `reassociation_bound` | unknown | section 7 |
| unexposed functions compute the tree's value on lavapipe or any driver | not claimed | H2 is about `Admits`; the two-sum record refutes the tree's value for `-` on lavapipe |
| lavapipe reassociated `((r*r)*r)*k` as `(r*(r*k))*r` | observed (cited) | issue #443; not re-measured; that order is one that `Admits` admits |
| item 3 of the issue (order-preserving lowering) | out of scope | — |

`scripts/tested-claims.py` checks that the tested claim states what the check observed. A
refuted or unproven hypothesis is reported as such in `README.md`, not weakened.

## 10. What would refute

- **H1**: no proof for the definitions as written. The definitions are not changed to make the
  proof go through without recording a deviation; a counterexample is recorded.
- **H2**: an unexposed `e` and an `ops` with `Comm ops` where `Admits` gives a value other than
  the tree's (found by the proof failing; recorded as a counterexample). A weaker statement is
  reported as weaker, not as H2.
- **H3**: a pair of bit patterns on which `rne.add` or `rne.mul` is not commutative; then H2 for
  `rne` keeps `Comm` as an explicit premise.
- **H4**: a control that does not hold; for C1, C2 and C6, no concrete input found among 2^20
  pseudo-random inputs of the search (seed and count recorded) is reported as not found, not
  replaced by another expression.
- **H5**: one function on which the generator and the oracle disagree, or an oracle control that
  does not give its expected result.

## 11. Stopping rule

**Counting convention.** Counted: the physical lines (comments and blank lines included) of every
`.lean` file under `experiments/wgsl-reassociation/` written for this experiment, except
`Axioms.lean` and `lakefile.toml`. A module counts toward the hypothesis it serves; a module
serving two hypotheses counts in full toward both. A definition goes in the module of the first
hypothesis (in the order H1–H5) that uses it; if that rule is not followed, the strict
whole-file reading applies: every hypothesis that uses anything in a file counts the whole file.
Where the counting is ambiguous, the reading that gives the larger count is used. The Python
oracle is counted separately.

**Caps.** Guide about 600 Lean lines in all. Caps: H1 250 (the `Admits` inductive mirrors
`evalF32`, about 35 lines, with the chain cases; soundness is a structural induction), H2 300
(the chain lemmas of `Combines` under commutativity carry the work), H3 120, H4 200, H5 250
(Main and the list). Package cap 1200 Lean lines, about twice the guide, the same ratio as earlier
pre-registrations in the repository. Oracle cap 250 lines of Python. Any Lean process needing
more than 4 GiB is a cap too.

**At a cap.** The hypothesis's statement stays as written and is recorded `unknown`; what is
proven of it is reported. A hypothesis that depends on it (H2 and H4 on H1; H2 for `rne` on
H3; H5's theorems on H1–H2) is stated with the unknown one as an explicit premise, or recorded
unknown with it. At the package cap, the remaining hypotheses are recorded "not done". No cap is
raised after the work starts.

## 12. Records

`check.sh` writes, and the experiment commits, `records/build.json`: for each package that
`check.sh` builds (evident-std, the evidentc library, each required experiment of section 6, and
this package), the command, the wall-clock time in seconds and the maximum resident set size in
KiB (GNU `time -f "%e %M"`; the field is `null` with the reason when GNU time is absent), the
exit code, the Lean toolchain (`lean-toolchain`), the CPU model and the number of logical CPUs,
the date (UTC) and the revision of the repository. `records/exposure.json` holds the generator's
verdicts and the oracle's, per function, with the counts of exposed and unexposed functions in
each reading. No GPU record is made; the existing records of `experiments/gpu-conformance` are
cited, not changed.
