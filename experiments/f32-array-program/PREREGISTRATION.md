# f32-array-program: pre-registration

This document was written before any definition, proof, script or code of the experiment it
describes, and is committed alone. It fixes the question, the definitions, the hypotheses, the
predictions, the controls, what would refute each hypothesis, the stopping rule and the records,
so that the results in `README.md` can be read against it. It is not updated as the work changes;
a later deviation is recorded in `README.md` with its reason. The skeleton of the experiment
(`scripts/new-experiment.py f32-array-program`, library `F32ArrayProgram`) and its unit file
`governance/units/f32-array-program/package.json` are committed after this document, not with
it. Line numbers cited as `path:line` are those of the main branch at f72d2d0.

Notation: `rne` is `Evidentc.Binary32.rne`. `ops` ranges over every binary32 interface
(`Binary32Ops`), as in `F32Program.evalWith`. **Kernel-decided** means proven by `decide` or `rfl`
in the Lean kernel; it excludes `#guard` (which is evaluated by the compiled program, not checked
by the kernel) and `native_decide` (`Lean.ofReduceBool`). The word is used in this sense only.
"Predicted now" marks a prediction made in this document, before any measurement.

## 1. Question

Issue #441: an `F32Program` has one `f32` result (`Evidentc/Ir.lean:1308-1314`), so a function
with three outputs that share work becomes three functions that each redo it. The issue reports an
OKLab conversion ported as three single-result functions, which computes nine cube roots per
colour instead of three. Measured there (Rust 1.97.1, x86_64, release, median of 31 runs, per
colour): the three functions called in turn 281 ns; the three cube roots alone, generated, 92 ns;
the reference, the same formula written once with `powf`, 32 ns (281 / 32 ≈ 8.7). The values are
unaffected; the cost is the only problem. The integer IR has `ArrayProgram` (#100) for several
results (`Evidentc/Ir.lean:979-983`); the `f32` IR has nothing like it.

This experiment asks: can an `f32` program with several results, `F32ArrayProgram`, be defined
beside `F32Program` with a check, a semantics over every binary32 interface, Rust `[f32; N]` and
WGSL `array<f32, N>` lowerings with lowering theorems like those of `ArrayProgram`, and a rewrite
that shares a subexpression used by several results and by the trailing declarations, proven to
keep every bit; does the rewrite reduce the nine cube-root computations of an OKLab-shaped program
to three; how much of the time does that save on the CPU, and how much of that saving comes from
the rewrite rather than from rustc merging identical operations once they are in one function;
and does the same form serve a second, unrelated program (complex division from
`experiments/complex-pairs`)?

Out of scope: any change to `Evidentc/`, `std/` or another experiment; WGSL `vecN<f32>`, structures
and Rust tuples; redefining `F32Program.rewrite` through `F32Program.toArray` (section 3.5);
multi-result versions of `F32DivRecip`, `divPow2` and `Rename`; cost measures
(`Evidentc/Target/Cost.lean:271`, `:293`) and a WESL package entry for the new form; merging
declaration chains that differ only in their names (value numbering or copy propagation, section
6, C4); any GPU run; the accuracy of the cube root (section 3.6).

### 1.1 Decisions of the maintainer reflected here

Seven questions were settled before writing. Each is stated with the answer chosen.

1. Shape of the IR. Question: is a function with several results a change to `F32Program` (a list
   of results in place of one), or a separate form beside it? Answer: a separate
   `F32ArrayProgram` (params, body, decls, results), `F32Program` unchanged; `F32Program` is
   connected later through a `toArray`, as the `u32` IR does. This experiment defines
   `F32Program.toArray` and proves its two facts; what is left for later is in section 3.5.
2. Return type. Question: which types carry the results: a Rust array or tuple, a WGSL array,
   `vecN<f32>` or a structure? Answer: WGSL `array<f32, N>` only, Rust `[f32; N]`; no `vecN`, no
   structure, no tuple (section 3.3).
3. Scope of sharing. Question: does the sharing pass look at the results only, as the current
   `f32` pass does, or also at the trailing declarations, as the `u32` pass does? Answer: the
   trailing `decls` as well as the results (section 3.4); both placements of the cube roots are
   tested (section 3.6, H4, control C3).
4. Order of candidates. Question: are the candidates sorted largest first, as in the `u32` pass,
   or kept in the current `f32` order? Answer: the current `f32` order, outermost first, unsorted,
   so that `decide` computes the pass (section 3.4).
5. The time target. Question: is the third "done when" item of #441 (within 3 times a `powf`
   reference) kept as worded, or restated? Answer: restated relative to the cube roots alone,
   with the original reported beside it (section 3.8).
6. Placement. Question: is the form added to `evidentc-core` directly, or incubated first?
   Answer: incubated as an experiment; placement into `evidentc-core` is assessed after, not as a
   small addition (section 8).
7. A second consumer. Question: is the form tried on a program other than the OKLab-shaped one,
   and which? Answer: one function of `experiments/complex-pairs` is moved to the new form
   (section 3.7, H8).

## 2. Searched before writing

- `Evidentc/Ir.lean:979-1050`: `ArrayProgram` (`params`, `body`, `results : List Expr`); `eval`
  maps the results in order after the body (`:986-990`); `length_of_mapM_eq_some` (`:994`) and
  `ArrayProgram.length_eval` (`:1014`); `checked` (`:1046-1050`) requires at least one result,
  because a WGSL array type has at least one element (docstring `:1030-1045`).
- `Evidentc/Ir.lean:1308-1314`: `F32Program` has `params`, `body`, `decls : List (String × FExpr)`
  and one `result : FExpr`. `bindParams` (`:1443`), `execFDecls` (`:1455`), `evalWith` (`:1460`),
  `eval` (`:1530`). `checked` (`:1878-1883`) is built from helpers that take the single result as
  an argument: `fDeclsInScope us fs r ds` (`:1801`), `declsRead r ds` (`:1822`),
  `F32Program.valuesRead` (`:1841`), `F32Program.inScope` (`:1850`).
- Lowerings of `ArrayProgram`: Rust `Ir.ArrayProgram.toRust` (`Evidentc/Ir/RustLower.lean:398`) to
  `Rust.ArrayFnDef` (`Evidentc/Target/Rust.lean:395`), with `toRust_eval`, `toRust?_eval`,
  `toRust?_ok_iff` (`RustLower.lean:466`, `:481`, `:491`), proven with
  `Ir.execStmts_stmtsToRust_mapM` (`RustLower.lean:423`); WGSL `Ir.ArrayProgram.toWgsl`
  (`Evidentc/Ir/WgslLower.lean:580`) to `Wgsl.ArrayFnDef` (`Evidentc/Target/Wgsl.lean:508`), with
  `toWgsl_eval`, `toWgsl_noConstArith`, `toWgsl?_eval`, `toWgsl?_noConstArith`, `toWgsl?_ok_iff`
  (`WgslLower.lean:618`, `:637`, `:650`, `:661`, `:671`). Arrays rather than structures or tuples
  are a stated choice (`WgslLower.lean:76-79`).
- Lowerings of `F32Program`: `Ir.F32Program.toRust` (`RustLower.lean:661`) to `Rust.F32FnDef`
  (`Target/Rust.lean:384`), `Ir.FExpr.toRust_evalF32` (`:668`), `Ir.execFDecls_toRust` (`:727`),
  `Ir.F32Program.toRust_evalF32` (`:743`), `toRust?_eval` (`:782`), `toRust?_ok_iff` (`:793`);
  `Ir.F32Program.toWgsl` (`WgslLower.lean:846`) to `Wgsl.F32FnDef` (`Target/Wgsl.lean:498`),
  `Ir.FExpr.toWgsl_evalF32` (`:880`), `Ir.execFDecls_toWgsl` (`:943`),
  `Ir.F32Program.toWgsl_evalF32` (`:959`), `toWgsl_noConstArith` (`:1027`), `toWgsl?_eval`
  (`:1043`), `toWgsl?_noConstArith` (`:1055`), `toWgsl?_ok_iff` (`:1065`).
- Array types: the templates take an element type (`Target/Rust.lean:661`, `Target/Wgsl.lean:818`);
  `arrayType` fixes `u32` (`Target/Rust.lean:824-825`, `Target/Wgsl.lean:953-954`); an `f32`
  instance already exists for the indexed form, `f32ArrayType` (`Target/RustF32Indexed.lean:138`,
  `Target/WgslF32Indexed.lean:151`), and is reused.
- `f32` sharing (`Evidentc/Ir/F32Rewrite.lean`): `F32Program.share` appends `t = e` to `decls` and
  replaces `e` in the result only (`:347-350`); `execFDecls_share` (`:330`);
  `f32ShareCandidates` takes the repeated non-leaf subterms of the result, outermost first,
  unsorted (`:384-386`), chosen so that `decide` reduces the pass (`:28-35`); `shareAll` (`:391`),
  `rewriteCore` (`:439-442`), `rewrite_evalWith` over every interface (`:457`), `rewrite_checked`
  (`:478`), composed with the lowerings (`:487`, `:494`). The pass looks at the result only.
- `u32` sharing across results (`Evidentc/Ir/Rewrite.lean`): `ArrayProgram.share` (`:720-726`)
  inserts `t = e` among the trailing declarations of the body before the first one that contains
  `e` and rewrites the later declarations and every result; `shareable` is the trailing
  declarations followed by the results (`:760-761`); `shareCandidates` sorts largest first
  (`:753-756`). `Program.toArray` (`:1019`) and `Program.rewriteCore` (`:1034`) define the
  single-result rewrite through the array form.
- Declarations spliced twice under different prefixes, as `Exp.decls` with the renaming does
  (`experiments/f32-transcendentals/README.md:68`), put repeated work in declarations whose
  names differ; neither sharing pass merges two chains that differ only in names (C4).
- `experiments/complex-pairs/README.md:169`: "Each component is a function of its own, so a
  caller that needs both components of a quotient evaluates the shared subexpressions
  (`c·c + d·d`, or `r` and `t`) twice unless the compiler merges them. Returning both components
  from one function would need a structured result, which the shared IR does not have." (also
  `:183`). The programs are `naiveDen`, `divNaiveReProgram` and `divNaiveImProgram`
  (`experiments/complex-pairs/ComplexPairs/Defs.lean:172-184`). That package requires mathlib
  (`experiments/complex-pairs/lakefile.toml:9-10`), so it is not imported here (section 3.7).
- `experiments/derived-reuse/README.md:182-188`: there, a reduction in work did not give a
  reduction in time. Timings here are therefore measured, not inferred from counts.
- No cube root, `cbrt` or OKLab exists in the repository (searched, case-insensitive: `cbrt`,
  `cube root`, `cuberoot`, `cubeRoot`, `oklab`). `FExpr` has no cube root
  (`Evidentc/Ir.lean:1269-1305`).

## 3. Definitions fixed now

All definitions are siblings of the library's, in the experiment, under the namespaces they
would have in the library (`Evidentc.Ir`, `Evidentc.Rust`, `Evidentc.Wgsl`); the experiment's
concrete programs, controls and the generator are in the namespace `F32ArrayExp`.

### 3.1 The program and its semantics

- `F32ArrayProgram`: `params : List (String × Ty)`, `body : List Stmt`,
  `decls : List (String × FExpr)`, `results : List FExpr`.
- `F32ArrayProgram.evalWith ops args : Option (List F)`: the guard and `bindParams` of
  `F32Program.evalWith`, then `execStmts`, then `execFDecls`, then
  `results.mapM (·.evalWith ops env fenv)`. `eval` is the case `rne` on bit patterns.
- `F32Program.toArray p = ⟨p.params, p.body, p.decls, [p.result]⟩`.

### 3.2 The check

`F32ArrayProgram.checked` is the conjunction of `F32Program.checked` (`Evidentc/Ir.lean:1878-1883`)
with "every result is `FExpr.checked`" in place of "the result is", `!results.isEmpty`, and the
result-dependent helpers applied to all results: a declaration is read by a later declaration or
by some result; the `u32` values read by some declaration or result; every result in scope after
the declarations. These helpers are written in the experiment as functions of a predicate on
names (as `Ir.valuesRead` already takes `after`, `Evidentc/Ir.lean:567`); the existing helpers are
not changed (their generalization is part of a later move).

### 3.3 Lowerings

- Rust: `Rust.F32ArrayFnDef` (name, params, body, lets, results), printed
  `pub fn name(p: T, ...) -> [f32; N] { body; let x: f32 = e; ...; [r1, ..., rN] }`, with
  `f32ArrayType`, and `evalF32 ops args : Option (List F)`.
- WGSL: `Wgsl.F32ArrayFnDef`, printed
  `fn name(p: T, ...) -> array<f32, N> { body; let x: f32 = e; ...; return array<f32, N>(r1, ..., rN); }`,
  with `f32ArrayType`, `evalF32`, and `noConstArith`.
- `Ir.F32ArrayProgram.toRust`, `toRust?`, `toWgsl`, `toWgsl?`: the statements, declarations and
  expressions printed by the existing lowerings; `toRust?` and `toWgsl?` return an error unless
  `checked`.
- No `vecN<f32>`, no structure, no tuple (decision 2).

### 3.4 Sharing

- `F32ArrayProgram.share p e t`: applies when `e` does not mention `t`, no declaration is named `t`
  or mentions `t`, no result mentions `t`, some declaration or result contains `e`, and the
  declarations from the first one that contains `e` onward do not declare a name that `e` reads
  (as the `u32` `shareBlock`, `Evidentc/Ir/Rewrite.lean:656`; control C10). It then
  inserts `t = e` before the first declaration whose right-hand side contains `e` (after all
  declarations when only results contain it), and replaces `e` by `.var t` in that declaration, in
  every later declaration and in every result. Otherwise the program is unchanged.
- Candidates (decision 4): the non-leaf subterms of the declarations' right-hand sides, in order,
  followed by those of the results, in order, each subterm list outermost first
  (`FExpr.subterms`), filtered to those that occur at least twice in that concatenation; no
  sorting, no definition by well-founded recursion, as `f32ShareCandidates`
  (`Evidentc/Ir/F32Rewrite.lean:384-386`) but over declarations and results (decision 3).
- `shareAll`: as `F32Program.shareAll` (`F32Rewrite.lean:391`): the first candidate whose sharing
  gives a checked, changed program, bound to `shareName k`; repeated, with fuel the number of
  non-leaf subterms of the declarations and results.
- `rewrite`: powers expanded (`FExpr.expandPow`) in the declarations and the results, then
  `shareAll`; if nothing is shared, the program unchanged; with its `Log`, as
  `F32Program.rewriteCore` (`F32Rewrite.lean:439-442`) and `F32Program.rewrite` (`:452`).

### 3.5 What this experiment does with `F32Program` (decision 1)

It defines `F32Program.toArray` (section 3.1) and proves that it keeps the value (as a one-element
list) and the check (H1). It does not redefine `F32Program.share`, `shareAll` or `rewrite` through
`toArray`, does not change `F32Program`, and does not touch any existing statement: those would
change `Evidentc/`, and are left for the pull request that moves the form into the core, after the
assessment. Whether `F32Program.rewrite` defined through `toArray` keeps the existing theorem
statements (`F32Rewrite.lean:457`, `:478`, `:487`, `:494`) is not tested here.

### 3.6 The OKLab-shaped programs

The OKLab conversion of #441 is not in the repository. The programs here are written from the
published OKLab definition, linear sRGB `r`, `g`, `b` to `L`, `a`, `b`, with its two matrices as decimal literals of ten digits
(`FExpr.lit m 10`; a negative entry is `.neg (.lit m 10)`, the negation of a literal, multiplied
and added like the others, since neither Rust nor WGSL has a negative literal token,
`Evidentc/Ir.lean:1281-1283`):

- `l = 0.4122214708·r + 0.5363325363·g + 0.0514459929·b`,
  `m = 0.2119034982·r + 0.6806995451·g + 0.1073969566·b`,
  `s = 0.0883024619·r + 0.2817188376·g + 0.6299787005·b`;
- with `l' = root(l)`, `m' = root(m)`, `s' = root(s)`:
  `L = 0.2104542553·l' + 0.7936177850·m' − 0.0040720468·s'`,
  `a = 1.9779984951·l' − 2.4285922050·m' + 0.4505937099·s'`,
  `b = 0.0259040371·l' + 0.7827717662·m' − 0.8086757660·s'`.

**The cube root.** `FExpr` has no cube root, and the generated cube root of #441 is not in the
repository. The programs use a fixed stand-in, fixed now:
`root(x) = sqrt(sqrt(x · sqrt(sqrt(x))))`, which is `x^(5/16)` over the reals, not `x^(1/3)`.
It has four square roots and one product, and no repeated non-leaf subterm of its own, so each
occurrence of `root(l)` is one candidate of the sharing pass and the count of `sqrt` nodes counts
the root computations (4 per root). Its accuracy as a cube root, and the closeness of the outputs
to OKLab, are not claimed; it stands in for the position and the cost of the cube roots. Its cost
is not that of the cube root of #441, which is why the run measures the roots alone (section 7.3).

`l`, `m`, `s` are declarations in every variant. The variants, all with `f32` parameters
`r`, `g`, `b` and no `u32` statements:

- **R (roots in the results).** Results `[L, a, b]` with `root(l)`, `root(m)`, `root(s)` written
  inline in each: nine roots, 36 `sqrt` nodes.
- **D (roots in declarations, per result).** Nine declarations, one per result and root
  (`L_l = root(l)`, ..., `b_s = root(s)`), each a single expression; each result reads its own
  three: nine roots, 36 `sqrt` nodes, all in trailing declarations.
- **D0 (written once).** Three declarations `l_ = root(l)`, `m_ = root(m)`, `s_ = root(s)` read by
  all results: three roots, 12 `sqrt` nodes; what an author would write by hand.
- **S (three single-result functions).** Three `F32Program`s `oklab_l`, `oklab_a`, `oklab_b`, each
  with the declarations `l`, `m`, `s` and its result as in R: the form of #441.
- **Roots alone.** An `F32ArrayProgram` with parameters `l`, `m`, `s` and results
  `[root(l), root(m), root(s)]`.
- **Reference.** Hand-written Rust, the same matrices with `powf(1.0 / 3.0)` for the cube roots,
  written once, as the reference of #441. It is not bit-compared (it computes another function).

If decision 3 matters, it shows on D, where the repeated roots sit in declarations only; both R
and D are rewritten and measured.

### 3.7 The function moved from complex-pairs (decision 7)

The naive complex division, `complex_div_naive_re` and `complex_div_naive_im`: it is the case that
`experiments/complex-pairs/README.md:169` names (`c·c + d·d` evaluated twice), it uses only `+`,
`−`, `·`, `/` (no `selectLt`), and its shared subexpression sits in both results. The FExprs are
copied verbatim from `experiments/complex-pairs/ComplexPairs/Defs.lean:172-184` (parameters `a`,
`b`, `c`, `d`, `f32`, no declarations), because that package requires mathlib and an import would
take this experiment's closure outside `core.dependency-closure`. Defined here:
`divNaiveRe` and `divNaiveIm` (two `F32Program`s, the copies) and `divNaiveArray`
(`F32ArrayProgram`, results `[re, im]`). `experiments/complex-pairs` itself is not changed. What
is compared: the operation counts of `divNaiveArray.rewrite.1` against the two single-result
programs together (kernel-decided), the values (proven), and the bits of the compiled Rust
functions (tested). No timing. Smith's division is not moved.

### 3.8 The "done when" items of #441, as this experiment reads them

1. "An `f32` program can return several values (an array or a tuple), lowered to `[f32; N]` in
   Rust and `array<f32, N>` or `vecN<f32>` in WGSL, with lowering theorems like those of
   `ArrayProgram`." Read with decision 2: arrays only (H1, H2).
2. "Its rewrite shares a subexpression used by several results, as the `u32` rewrite does." Read
   with decisions 3 and 4 (H3, H4). If H7 holds (rustc merges the identical square roots), the
   time saving would appear without the rewrite; therefore done item 2 is judged by
   H4's counts only; timing never credits share unless the unrewritten function is more than 10%
   slower.
3. The third item, side by side:

   | The issue's wording | Restated by the maintainer (decision 5) |
   |---|---|
   | "On the OKLab conversion above, the Rust output is within 3 times the reference (the cube roots themselves are a separate issue)." | "On the OKLab conversion, the Rust output is within about 1.2 times the time of the cube roots alone." |

   Reason: the original depends on the speed of the cube roots, which is a separate issue: in
   #441 the three cube roots alone take 92 ns, already 2.9 times the 32 ns reference, so "within 3
   times" leaves about 4 ns for everything else and is met or missed by the cube roots, not by
   the sharing. In this experiment the restated item is computed as: the median of the rewritten
   R (and, separately, of the rewritten D) against 1.2 times the median of the roots alone, both
   measured in the same run (section 7.3). The original item is also computed, against the
   reference of the same run, and reported; it is not an acceptance condition.

   With the stand-in, neither wording is judged here; #441's done-condition 3 is left open. Under
   the assumed additive model (T(rewritten) = T(roots) + c, with c not depending on the root), the
   ratio 1 + c/T(roots) falls as the root gets more expensive, so the restated bound met on the
   stand-in is offered as evidence, not a test, that a costlier real cube root would meet it too.
   Missing it on the stand-in decides nothing. The original wording divides a stand-in time by a
   powf time; the two compute different functions, so it is reported for information only.

## 4. Hypotheses

- **H1 (semantics and check; proven).** `F32ArrayProgram.evalWith`, `eval` and `checked` as in
  sections 3.1 and 3.2, with: `length_evalWith` (a list of values has the length of `results`);
  `F32Program.toArray` keeps the value, `p.toArray.evalWith ops args = (p.evalWith ops args).map
  ([·])`, and the check, `p.toArray.checked = p.checked`, for every `F32Program` `p`, interface
  and argument list; and kernel-decided: a program with no results is not checked.
- **H2 (lowerings; proven, new theorems).** For every checked `F32ArrayProgram`, every interface
  `ops` and every argument list, the Rust AST and the WGSL AST return the IR's list:
  `toRust_evalF32`, `toRust?_eval`, `toRust?_ok_iff`, `toWgsl_evalF32`, `toWgsl_noConstArith`,
  `toWgsl?_eval`, `toWgsl?_noConstArith`, `toWgsl?_ok_iff`. These are new theorems about the new
  ASTs, not instances of the existing program-level ones; their proofs are expected to use the
  existing expression- and declaration-level theorems (`Ir.FExpr.toRust_evalF32`,
  `Ir.execFDecls_toRust`, `Ir.FExpr.toWgsl_evalF32`, `Ir.execFDecls_toWgsl`) with `mapM` over the
  results, as `Ir.execStmts_stmtsToRust_mapM` does for `ArrayProgram`, and no new reasoning about
  `FExpr`.
- **H3 (sharing across results and trailing declarations keeps every bit; proven).** For every
  `F32ArrayProgram` `p`, `e`, `t`, interface and argument list:
  `(p.share e t).evalWith ops args = p.evalWith ops args`; the same for `shareAll` and
  `rewrite` (`rewrite_evalWith`, and `rewrite_eval` under `rne`); `rewrite_checked` (a checked
  program stays checked); `length_rewrite` (the number of results is kept); and, composed with H2,
  `rewrite_toRust?_eval` and `rewrite_toWgsl?_eval`. Where `e` has no value, the first
  declaration or result that contains it has none either.
- **H4 (the OKLab-shaped program as one checked program; kernel-decided, text counts tested).**
  R, D, D0 and the roots alone are checked, and so are the three programs of S. The rewrite of R
  and the rewrite of D each have 12 `sqrt` nodes in their declarations and results (three roots),
  against 36 before; D0's rewrite is D0 (nothing to share). For every interface, R, D and D0 have
  the same value, and each component equals the value of the corresponding program of S (proven,
  by unfolding or `rfl`). The printed Rust and WGSL of the rewritten R and D contain the square
  root 12 times (Rust `.sqrt()`, WGSL `sqrt(`), counted by `check.sh` (tested, on the printed
  text).
- **H5 (bits on the target; tested).** On the colours of section 7.1, the compiled Rust functions
  of S (called in turn), of R, D (unrewritten), of R and D rewritten, and of D0 return the same
  bits, NaN compared as NaN (the payload is not claimed, `Evidentc/Ir/F32Rewrite.lean:13-14`); they
  agree with the Lean vectors written by the generator and with an independent Python
  implementation in binary32 (section 7.2). The printed WGSL passes `naga` validation. A tested
  claim at one revision, one machine.
- **H6 (speed of the shared function; measured, the prediction of section 5).** The median time
  per colour of the rewritten R and of the rewritten D, against D0, S, the roots alone and the
  reference, measured in one run by the protocol of section 7.3, and compared as ratios within
  that run.
- **H7 (one function without sharing; measured).** The median time of R and D *unrewritten*, as
  one function with three results, in the same run. This control separates rustc's own merging of
  identical operations inside one function from the rewrite: if the unrewritten function is
  within 10% of the rewritten one, the gain of H6 is attributed to the one-function form, not to
  `share`, and H6 is reported that way. If H7 holds, the time saving would appear
  without the rewrite: done item 2 is judged by H4's counts only; timing never credits share
  unless the unrewritten function is more than 10% slower.
- **H8 (a second consumer; kernel-decided, proven, tested).** `divNaiveArray` (section 3.7) is
  checked (kernel-decided); its rewrite binds `c·c + d·d` once, so that the rewritten program has
  6 products, 3 additions or subtractions and 2 divisions, against 8, 4 and 2 in the two
  single-result programs together (kernel-decided counts of `FExpr` nodes); for every interface
  its value is `[re, im]` with `re` and `im` the values of `divNaiveRe` and `divNaiveIm` (proven);
  its compiled Rust function returns the same bits as the two single-result functions printed here
  from the same FExprs on the vectors of section 7.1 (tested).

What every hypothesis rests on besides its proof or test is **assumed**, as elsewhere in the
repository: the Rust and WGSL AST semantics agree with rustc and WGSL implementations on the
emitted subset; the printers print the ASTs; Rust's `f32` `+`, `−`, `·`, `/` and `sqrt` are
binary32 with round-to-nearest-even.

## 5. Predictions made now

**H6, predicted now, as ratios within one run.** With T(x) the median time per colour of variant
x in the run of section 7.3. The reasoning, from #441: there the 281 ns of S is almost all cube
roots (nine roots, `3 × 92 = 276` ns, and ≈ 5 ns of matrix work), so computing each root once
leaves the roots alone plus the matrix work, which is what D0 computes. The cube root here is the
stand-in of section 3.6, so no prediction is made in nanoseconds; predicted now:

- (a) T(rewritten R)/T(D0) and T(rewritten D)/T(D0) are 0.95–1.05; **missed** if outside
  0.90–1.10 (independent of the root's cost).
- (b) T(S)/T(rewritten R) is 2.3–3.2; **missed** if below 2.0.
- (c) T(rewritten R)/T(roots alone) is 1.0–1.5; **missed** if above 1.7 or below 0.95. This is
  wider than #441's ≈ 1.05 because the stand-in root (four `sqrt` and one product) is light, so
  the matrix's ≈ 30 flops are a larger share.

The "done when" item 3 (section 3.8) is not predicted: with the stand-in, neither wording is
judged here, and #441's done-condition 3 is left open. The restated bound is computed and offered
as evidence only, and the original wording is reported for information only (section 3.8).

**H7, predicted now.** Inside one function, LLVM merges identical `f32` operations and square
roots (no fast-math is needed to merge two identical correctly rounded operations), so the
unrewritten R and D are predicted within 10% of the rewritten ones; the gain of H6 would then be
attributed to the one-function form. Either outcome is reported.

**H4 and H8, predicted now.** The counts are those stated in the hypotheses (12 against 36; 6, 3,
2 against 8, 4, 2).

## 6. Controls

Kernel-decided, in `F32ArrayProgram/Controls.lean`:

- **C1 (sharing in one result only).** A mutant `share` that replaces `e` in the first result
  only (applied only when the first result contains `e`), run through the same `shareAll` on R,
  must leave more than 12 `sqrt` nodes; its count is recorded. It keeps the value, so it is caught
  by the count of H4, not by the bits.
- **C2 (a reassociated expression).** A mutant `share` that treats `(x + y) + z` and
  `x + (y + z)` as one expression, on a program with both as results, gives under `rne` on
  `x = 1`, `y = z = 2^-24` a value different from the program's (`1` against `1 + 2^-23`). Its
  printed Rust is the negative control of H5 (section 7.1).
- **C3 (results only; decision 3).** The pass restricted to the results (the candidate set of
  `f32ShareCandidates`, results rewritten only) leaves D at 36 `sqrt` nodes and brings R to 12.
- **C4 (chains that differ in names: a limit).** A two-declaration chain spliced twice under two
  prefixes (`p_y1 = f(x)`, `p_y2 = g(p_y1)`, `q_y1 = f(x)`, `q_y2 = g(q_y1)`, results reading
  `p_y2` and `q_y2`): the rewrite shares `f(x)` and not `g(·)`. This states what the pass does not
  do; it is not a failure.
- **C5 (no results).** A program with `results = []` is not checked.
- **C6 (capture).** `share e t` with `t` already a declaration name, or mentioned by a result,
  returns the program unchanged.
- **C10 (re-declaration).** The program `x = a; y = x + 1; x = b; z = x + 1` (parameters `a`,
  `b`, `f32`; results `[.var "y", .var "z"]`; `1` is `.lit 1 0`) is not checked
  (`declNamesFresh`), and is kernel-decided to be so; H3 is stated for every program, checked or
  not, and without the guard of section 3.4 sharing `x + 1` before `y` would make `z` equal
  `a + 1` (a later declaration hides an earlier one of the same name, as `execFDecls` prepends).
  `share` with `e = x + 1` and `t = "t0"` returns the program unchanged (section 3.4).

Tested, in `check.sh`:

- **C7.** The Rust bits check (H5) run with the printed function of C2's mutant in place of the
  rewritten program must fail on at least one input. C2's program takes `x`, `y`, `z`, so the
  colours of section 7.1 do not apply: it runs on its own inputs, fixed now: `(1, 2^-24, 2^-24)`,
  `(2^-24, 2^-24, 1)`, and 1024 triples from the generator of section 7.3, each component
  `(x >> 8) as f32 · 2^-24`; it must differ from the unmutated function in bits on at least one,
  and is predicted to on the first (C2: `1` against `1 + 2^-23`).
- **C8.** The Python check (section 7.2) must reject a copy of the Lean vectors with one bit of one
  output changed.
- **C9.** `check.sh` fails if the printed text of the rewritten R has other than 12 square roots
  (H4), and is run once on the unrewritten R, where it must fail.

Controls of the timing (H6, H7), in the same run: S, the reference, the roots alone (in #441:
281 ns, 32 ns and 92 ns; given for context, not predicted here), the unrewritten one-function R and D (H7), and D0
(the hand-written sharing, the floor for the rewrite).

## 7. Tests and measurements

### 7.1 The Rust bits check (H5, H8)

Colours (fixed now): `(0,0,0)`, `(1,1,1)`, `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, `(0.5,0.25,0.125)`,
`(-0,0,0)`, `(-0.1,0.5,0.5)`, `(0.5,-1,0.25)`, the smallest positive subnormal `0x00000001` in
each component in turn with the others `0.5`, the largest finite value `0x7F7FFFFF` in `r`,
`+∞` in `g`, `-∞` in `b`, the quiet NaN `0x7FC00000` in `r`, a negative NaN `0xFFC00000` in `g`, a
signalling NaN `0x7F800001` in `b`, and 1024 colours from the generator of section 7.3. Negative
components and NaNs give NaN square roots; they are compared as NaN. For H8: the quadruples
`(a, b, c, d)` of the same kinds (zeros of both signs, `(0,0)` as divisor, subnormals, the largest
finite value, infinities, NaNs) and 1024 generated quadruples. The check program `check_bits.rs`
is hand-written Rust (no crates), compiled with the pinned `rustc` (`RUSTUP_TOOLCHAIN=1.97.1`),
and compares by bits except NaN.

### 7.2 The Python check (H5, H8)

`check_vectors.py` recomputes the outputs of R (one formula, written from section 3.6) and of the
naive division in binary32, rounding every operation of `+`, `−`, `·`, `/` and `sqrt` from binary64
to binary32 with `struct` (binary64 is wide enough for these operations to round once in
binary32), and compares them with the Lean vectors by bits except NaN. It is independent of the
Lean model. Because `struct.pack('f', …)` raises on overflow (for example H8's `c·c` at
`0x7F7FFFFF`), each value is first range-checked explicitly: a finite binary64 value of
magnitude at least `2^128 − 2^103` (the midpoint above the largest finite binary32, which ties
to infinity) becomes `±∞` with its sign, and only smaller values go through `struct`.

### 7.3 The timing protocol (H6, H7)

- **Build.** The printed Rust of every variant is compiled as one library crate (`rustc
  --crate-type rlib`), and the benchmark `bench_oklab.rs` (hand-written, no crates) links it with
  `--extern` (no `#[inline]`, no LTO). Since rustc 1.75, small functions of another crate may be
  inlined across crates, so the separate crate alone does not reliably prevent inlining; each
  variant is therefore called through `std::hint::black_box(f as fn(..) -> ..)`, so that the call
  is indirect and the function is not inlined into the caller. Both with the pinned `rustc` 1.97.1,
  `-C opt-level=3 -C codegen-units=1`, edition 2021, the default target CPU (no
  `-C target-cpu`). The reference is in the benchmark source.
- **Inputs.** The same 4096 colours for every variant, linear sRGB in `[0, 1)`, from a xorshift32
  generator with seed `0x2545F491`, each component `(x >> 8) as f32 · 2^-24`. For the roots
  alone, `l`, `m`, `s` of the same colours, computed once before timing.
- **Runs.** Each run calls one variant on every colour, passing inputs through
  `std::hint::black_box` and storing the outputs in an array read after the run; time by
  `std::time::Instant`; time per colour = run time / 4096. Three warm-up runs per variant, then 31
  timed runs per variant, the variants interleaved (one run of each in turn), all in one process.
  Reported per variant: the median, the minimum, the maximum and the quartiles.
- **Variants.** S (the three functions called in turn), the reference, the roots alone, R and D
  unrewritten, R and D rewritten, D0.
- **Recorded.** The CPU model and core count, the operating system and kernel, `rustc -Vv`, the
  flags, the revision, the date, and whether the machine was shared; frequency scaling is not
  controlled and is stated as such.
- The run is by hand, not in CI, recorded once in `records/timing.json`, with the rule
  `!unrecorded` in `tested-claims.txt`, as `experiments/assumed-ops` does; `check.sh` has no time
  threshold. The timing claims are therefore `unknown` (one run by hand, recorded in
  records/timing.json, not repeated by CI), not `tested`: `scripts/tested-claims.py:260-263`
  fails a `tested` claim under `!unrecorded`, and `assumed-ops` records its times as `.unknown`
  (`experiments/assumed-ops/AssumedOps/Claims.lean:97`).

## 8. Design and placement

- A new experiment `experiments/f32-array-program` (library `F32ArrayProgram`): Lean core,
  evident-std and evidentc only. No mathlib, no other experiment.
- Modules, by hypothesis (fixed now; the counting convention of section 11 uses this list):
  - H1: `F32ArrayProgram/Defs.lean` (sections 3.1, 3.2), `F32ArrayProgram/ToArray.lean`;
  - H2: `F32ArrayProgram/Target.lean` (the two ASTs, their semantics and printers),
    `F32ArrayProgram/Lower.lean` (the lowerings and theorems);
  - H3: `F32ArrayProgram/Share.lean`;
  - H4: `F32ArrayProgram/Oklab.lean` (section 3.6), `F32ArrayProgram/Controls.lean` (C1–C6,
    C10);
  - H5, H6, H7: `Main.lean` (the generator: the Rust library crate, the WGSL, the Lean vectors and
    the manifest), which serves all three;
  - H8: `F32ArrayProgram/ComplexPair.lean`, and `Main.lean`;
  - every hypothesis: the root module `F32ArrayProgram.lean`;
  - not Lean: `check_bits.rs` (H5, H8), `check_vectors.py` (H5, H8), `bench_oklab.rs` (H6, H7),
    `check.sh`; not counted: `Axioms.lean`, `lakefile.toml`.
- `check.sh` builds, searches for `native_decide`, runs the shared axiom check (allowed:
  `propext`, `Classical.choice`, `Quot.sound`), runs the generator, compiles and runs the Rust and
  Python checks and their negative controls, counts the square roots in the printed text (C9),
  validates the WGSL with `naga`, and runs every Lean process, the package's `lake build`
  included, under the memory bound of 4 GiB (`ulimit -v`). It does not run the benchmark.
- **Placement (decision 6).** One unit, `f32-array-program/package`, **proposed for**
  `evidentc-core`, by incubation (`docs/placement-policy.md:31-33`, `:41`): `F32ArrayProgram`, its
  check and semantics, `F32Program.toArray`, the Rust `[f32; N]` and WGSL `array<f32, N>`
  lowerings with their theorems, and the sharing across results and trailing declarations, meant
  to move next to `F32Program` and `ArrayProgram`. It is not proposed as a small addition
  (`docs/placement-policy.md:41`): it adds target AST structures. The concrete programs, controls
  and the generator are not part of the unit. The proposal is not a decision; the assessment
  follows `docs/placement-policy.md`. H8 is the evidence offered for `common.generality`; the
  timings are observations, which never change an assessment (`docs/placement-policy.md:171`).

## 9. Claims and status (planned)

| Claim | Planned status | Basis |
|---|---|---|
| `F32ArrayProgram` semantics, check, `length_evalWith`, `toArray` (H1) | proven | Lean theorems, every interface |
| no results is not checked (H1) | proven | kernel-decided |
| lowering theorems, Rust and WGSL (H2) | proven | new theorems, AST semantics |
| `share`, `shareAll`, `rewrite` keep every bit, check and length (H3) | proven | Lean theorems, every interface |
| OKLab-shaped programs checked; 12 against 36 `sqrt` (H4) | proven | kernel-decided |
| R, D, D0 and S agree (H4) | proven | Lean theorem, every interface |
| 12 square roots in the printed text (H4) | tested | `check.sh`, printed text |
| variants agree bit for bit on the target (H5) | tested | compiled Rust, Lean vectors, Python, one machine |
| WGSL valid (H5) | tested | `naga` validation |
| times of section 7.3 (H6, H7) | unknown | one run by hand, recorded in records/timing.json, not repeated by CI; one machine; not a claim that counts toward an assessment |
| complex division: checked, counts, values (H8) | proven | kernel-decided and Lean theorem |
| complex division: bits on the target (H8) | tested | compiled Rust, Python |
| controls C1–C6, C10 | proven | kernel-decided |
| controls C7–C9 | tested | `check.sh` |
| the AST semantics and printers match rustc and WGSL implementations; Rust `f32` is binary32 RNE | assumed | as elsewhere in the repository |
| WGSL values on a real implementation; accuracy of the stand-in as a cube root | not claimed | |

`scripts/tested-claims.py` checks that each tested claim states what the check observed.

## 10. What would refute

- **H1**: no proof of a statement as written, or a decided counterexample (for `toArray`, a
  program whose check or value differs). The definitions are not changed without recording a
  deviation.
- **H2**: a checked program whose lowered Rust or WGSL AST returns another list, or no proof; a
  proof that needs new reasoning about `FExpr` is recorded as a deviation from the expectation,
  not as a refutation.
- **H3**: a program, `e`, `t` and arguments on which `share`, `shareAll` or `rewrite` changes the
  value, the check or the length, or no proof.
- **H4**: a count other than 12 after the rewrite of R or of D, a variant that is not checked, or a
  text count other than 12.
- **H5**: one input on which two variants, or a variant and the Lean vectors, or the Lean vectors
  and Python, differ outside NaN payloads; WGSL that `naga` rejects.
- **H6**: the prediction is missed as stated in section 5, on any of its ratios within the run:
  (a) T(rewritten R)/T(D0) or T(rewritten D)/T(D0) outside 0.90–1.10; (b) T(S)/T(rewritten R)
  below 2.0; (c) T(rewritten R)/T(roots alone) above 1.7 or below 0.95. The "done when" item 3 is
  not judged with the stand-in (section 3.8): the restated bound is reported as evidence, the
  original wording for information only, and #441's done-condition 3 is left open. A miss is
  recorded, not hidden, and no variant or input is changed to pass. The timing claims stay
  `unknown` (section 9).
- **H7**: the prediction is missed if the unrewritten function is more than 10% slower than the
  rewritten one; the attribution of H6 then follows the measurement.
- **H8**: `divNaiveArray` not checked, counts other than stated, a value or a bit that differs
  from the two single-result programs.
- **A control not detected** (C1–C3, C5–C10): the check it controls is too weak, and the
  corresponding claim is not made until it is fixed.

## 11. Stopping rule

**Counting convention.** Counted: the physical lines (comments and blank lines included) of the
`.lean` files written for this experiment, except `Axioms.lean` and `lakefile.toml`.

1. Each hypothesis counts only the lines of the modules written for it, as listed in section 8.
2. A hypothesis does not count the modules it imports, whether of this experiment or of any other
   package.
3. The root module `F32ArrayProgram.lean` counts toward every hypothesis by its own lines only;
   its imports are not followed.
4. A module that serves two or more hypotheses counts in full toward each (`Main.lean` toward H5,
   H6, H7 and H8).
5. A definition goes in the module of the first hypothesis, in the order H1–H8, that uses it. If
   that rule is broken, the whole file that holds the definition counts toward every hypothesis
   that uses anything in it. This rule overrides rule 2.
6. Lines are counted and logged in `README.md` when each module is first written, before the next
   module is started, not after the build.

There is no clause that takes "the larger reading where ambiguous". A case that this convention
does not cover is recorded in `README.md` as a departure, with the count under each reading the
case allows, and the hypothesis is recorded `unknown` if any of those counts passes its cap.

**Caps** (each includes the root module's own lines). Lean: H1 300; H2 500; H3 350; H4 300;
H5 300 (`Main.lean`); H6 300 and H7 300 (the same `Main.lean`, which counts toward each); H8 450
(`ComplexPair.lean` and `Main.lean`). Guide about 1000 Lean lines in all; package cap 2000 Lean
lines, twice the guide. Non-Lean: `check_bits.rs` 250 lines, `check_vectors.py` 200 lines,
`bench_oklab.rs` 250 lines. Any Lean process needing more than 4 GiB, the package's `lake build`
included, is a cap too.

**At a cap.** Work on that hypothesis stops at once; its statement stays as written and is
recorded `unknown`; what is proven or tested of it is reported. A hypothesis that depends on it
(H2 and H3 on H1; H4 on H1 and H3; H5 on H2 and H4; H6 and H7 on H5's generator; H8 on H1–H3)
is stated with the unknown one as an explicit premise, or recorded `unknown` with it. At the
package cap, the remaining hypotheses are recorded "not done". No cap is raised after the work
starts.

## 12. Records

- `README.md`: the line counts per module, logged as each module is first written (section 11);
  the results against each hypothesis and prediction; every departure.
- `records/build.json`: one run of `check.sh`'s build from a state with no build output, committed
  once (wall time, peak resident set size and its method, exit code, toolchain, CPU, date,
  revision). `check.sh` writes its own measurements to `out/`, which is not tracked.
- `records/rust-check.json`: the inputs, the observed bits of every variant, and the results of the
  negative controls C7–C9.
- `records/timing.json`: the run of section 7.3, every variant's 31 times, the summary statistics
  and the recorded machine and toolchain; the ratios of section 5 and the evaluation of its
  prediction; the restated "done when" item 3 as evidence and the original for information only,
  neither judged (section 3.8). The claims of this record are `unknown` (section 9).
