# wgsl-reassociation

The question, the definitions, the hypotheses H1–H5, the controls and the stopping rule were
fixed before the work in [PREREGISTRATION.md](PREREGISTRATION.md); this README reports the
outcome against it, departures included.

## Counting reading decided after the results (2026-12-07)

Since 2026-12-07 the lines of the stopping rule are counted by the **narrow reading**: each
hypothesis counts only the lines of the files written for it (its own modules), and the root
module `WgslReassociation.lean` counts toward every hypothesis by its own 5 lines only. A
hypothesis does not count the modules of other hypotheses that it imports, nor the modules that
the root module imports. **The maintainer decided this reading on 2026-12-07, after the results
of this experiment had been seen**; it was not fixed before the work, and the outcomes of H1,
H2, H3 and H5 changed because of it.

The reasons given: the penalty rule of section 11 (a definition goes in the module of the first
hypothesis that uses it; if not, every hypothesis that uses anything in a file counts the whole
file) only has an effect under the narrow reading; H3's cap of 120 is below the cap of 250 of
H1, whose module H3 imports (`Comm.lean` builds on `Admits`), so the broad reading made H3 impossible from the start;
and the merged experiment `experiments/finite-graphs` counts its root module by its own lines
only. Section 11 also says that "where the counting is ambiguous, the reading that gives the
larger count is used", and the earlier record applied that clause to this question; the
decision reads the convention as settled, narrowly, on this point. A reader who keeps the
earlier reading has the outcomes of the superseded record (every hypothesis unknown), kept in
"Stopping rule as applied" below.

The penalty rule, checked by reading the modules at this revision (after the `Expr.neg` fix,
which added cases to existing definitions and no new definition): every definition is in the
module of the first hypothesis that uses it (`Combines`, `Admits`, `Terms`, `LetsAdmit`,
`FnAdmits` and their helpers in `Admits.lean`, H1; `chainLen`, `exposed`, `fnExposed` and `Comm`
in `Exposure.lean`, H2, the first to use `Comm`; `inlineExpr`, `inlined`, `fnExposedInlined`,
`e1`, `e2`, `e6` and `f8` in `Controls.lean`, H4, used by C1, C2, C6 and C8 before H5 uses them;
`chains`, `fnChainsInlined` and `examined` in `Application.lean`, H5). So the whole-file reading
applies to no file.

Counts by `wc -l` at this revision, after the `Expr.neg` fix (Departures, "`Expr.neg`"); they
are larger than the counts recorded before it by 7 lines in `Admits.lean`, 5 in
`Exposure.lean` and 1 each in `Controls.lean` and `Application.lean`. The broad counts are given
as recorded before the fix and as recounted after it, by the same rule:

| Hypothesis | Cap | Files counted under the narrow reading | Narrow | Broad (superseded), before / after the fix |
|---|---|---|---|---|
| H1 | 250 | `Admits.lean` 222, root 5 | 227 | 737 / 751 |
| H2 | 300 | `Exposure.lean` 179, root 5 | 184 | 737 / 751 |
| H3 | 120 | `Comm.lean` 55, root 5 | 60 | 737 / 751 |
| H4 | 200 | `Controls.lean` 193, `Search.lean` 63, root 5 | **261, past the cap** | **800 / 814, past the cap** |
| H5 | 250 | `Application.lean` 97, `Main.lean` 72, root 5 | 174 | 809 / 823 |
| Package | 1200 | every `.lean` file except `Axioms.lean` | 886 | 872 / 886 |

The broad reading counts, for each hypothesis, every module its modules import and the modules
the root module imports (H1–H3: the root module and the five modules it imports; H4: those and
`Search.lean`; H5: those and `Main.lean`). Under the narrow reading H1, H2, H3 and H5 are within
their caps and H4 is not; under the broad reading every hypothesis is past its cap. The oracle
(250 of 250 lines of Python) and the 4 GiB bound are as before.

Two assignments under the narrow reading rest on which files are written for which hypothesis.
`Comm.lean` counts toward H3 only: `rne_admits_iff` and `rne_fnAdmits_iff` there are the
statement of H2 for `rne`, which H3 names as its purpose; counted toward H2 as well, H2 would
be 239 lines, still within 300. `Controls.lean` counts toward H4 only, although H5's generator
uses its definitions `fnExposedInlined`, `e1`, `e2`, `e6` and `f8` (placed there by the rule
above); counted toward H5 as well, H5 would be 367 lines, past its cap of 250.

How "a module serving two hypotheses counts in full toward both" is read here: a module serves the
hypotheses whose statements and proofs it holds, not every hypothesis that imports it. Three
things support this for `Controls.lean`: section 8 assigns `Controls.lean` to H4 and
`Application.lean` and `Main.lean` to H5; each of the five definitions is first used by a control
of H4 (`fnExposedInlined` by C8, moved from `Exposure.lean` for that reason, Departures), so the
placement rule puts them there; and not counting what a hypothesis imports is the content of the
narrow reading itself. Section 8 also plans `Exposure.lean` for H2 and H3; H3 was written in its
own file, `Comm.lean`, and `Exposure.lean` holds no statement or proof of H3. Read by section 8's
plan instead, H3 would count `Exposure.lean` as well, 239 lines, past its cap of 120. Section 11
says that the larger count is used where the counting is ambiguous; this record takes the
assignments above as not ambiguous under the decided reading, and gives the other counts (H3
239, H5 367) so that the maintainer can judge otherwise.

**The package builds again at this revision**, with the case `neg` added for the negation node
`Expr.neg` of the WGSL AST (Departures, "`Expr.neg`"); `check.sh` passed in CI on the pull
request that added that case, and passed locally after the recount (`lake build` and `check.sh`),
with the committed records unchanged. So, under the narrow reading, H1,
H2, H3 and H5 are within their caps and are recorded by the criteria of the pre-registration
(Outcome, below), and H4 is past its cap (261 > 200) and stays `unknown`. H1 is about `Admits`
as now defined, with the case `neg`, which section 3.2 did not have.

## Stopping rule as applied

**Superseded on 2026-12-07** by "Counting reading decided after the results" above, for the
reading of which modules a hypothesis counts. The text below records the broad reading used
before, with its counts, which were made before the `Expr.neg` fix; after it, the same rule
gives 751, 814 and 823 in place of 737, 800 and 809.

The counting convention, as pre-registered (section 11, verbatim):

> **Counting convention.** Counted: the physical lines (comments and blank lines included) of
> every `.lean` file under `experiments/wgsl-reassociation/` written for this experiment, except
> `Axioms.lean` and `lakefile.toml`. A module counts toward the hypothesis it serves; a module
> serving two hypotheses counts in full toward both. A definition goes in the module of the
> first hypothesis (in the order H1–H5) that uses it; if that rule is not followed, the strict
> whole-file reading applies: every hypothesis that uses anything in a file counts the whole
> file. Where the counting is ambiguous, the reading that gives the larger count is used. The
> Python oracle is counted separately.

How the caps are read. The caps and the guide are those of section 11 of the pre-registration
(commit 3f93a86); the reading of the root module, of `Main.lean` and of the search tool below is
this README's:

- **Caps that stop work**: H1 250, H2 300, H3 120, H4 200, H5 250 Lean lines; the package cap of
  1200 Lean lines; the oracle cap of 250 lines of Python; and any Lean process needing more than
  4 GiB.
- **The guide of about 600 Lean lines in all is not a cap.** Exceeding it alone stops nothing and
  is not a violation; it is reported.
- The root module `WgslReassociation.lean` (imports only) serves every hypothesis, so, by the
  larger-count reading, it counts toward each of H1–H5. `Main.lean` counts toward H5. The tool
  that searches for the inputs of the controls counts toward H4.
- **Which modules a hypothesis counts: the larger count.** Whether "a module counts toward the
  hypothesis it serves" also counts the modules a hypothesis uses is ambiguous. Section 11
  settles an ambiguity: "Where the counting is ambiguous, the reading that gives the larger count
  is used." So a hypothesis counts every module of the experiment that its modules import,
  directly or through another module, and that includes the imports of the root module: the
  root module counts toward every hypothesis (above), and `WgslReassociation.lean` imports
  `Admits.lean`, `Exposure.lean`, `Comm.lean`, `Controls.lean` and `Application.lean`. Counted
  so:
  - H1, H2 and H3: the root module and every module it imports, 5 + 215 + 174 + 55 + 192 + 96
    = 737 lines, against caps of 250, 300 and 120;
  - H4: those and `Search.lean`, 737 + 63 = 800 lines, against 200;
  - H5: those and `Main.lean`, 737 + 72 = 809 lines, against 250.

  **Every hypothesis, H1 included, is therefore recorded `unknown`** (under this broad reading,
  superseded on 2026-12-07), as written and not
  weakened; what was shown for them was reported in "Shown at this revision, past the caps" (now
  "Shown at this revision"), not as claims. The caps are not raised and the counts are not redone to come within a cap.

  Smaller readings, for information only and not used for any claim: counting each hypothesis
  by the modules its own modules import, with the root module for its own 5 lines only, gives H1
  220 (within 250), H2 394, H3 449, H4 704 and H5 809 (each past its cap); counting each by its
  own modules only gives the rows of the log below. The smaller reading rests on this: the root
  module counts by rule for its own lines, and its imports reach a hypothesis only through a module
  of that hypothesis that imports it. Searched with `grep` for `import WgslReassociation`: only
  `Axioms.lean` (not counted) and `Main.lean` (H5) import the root module, so under that reading H5
  still counts 809 and H1–H4 do not count the root module's imports. Two reviews of this pull
  request read the
  root module differently (by its own lines only, or with the modules it imports); since the
  reading is ambiguous, the larger count is used. If the maintainers later settle the reading,
  the record can be revised accordingly.

Running log (each row appended after that hypothesis had been written and compiled, not while it
was being written; counts by `wc -l`):

| After | UTC | H1 | H2 | H3 | H4 | H5 | Package | Oracle |
|---|---|---|---|---|---|---|---|---|
| H1 (`Admits.lean` 215, root 1) | 2026-12-06T15:19:41Z | 216 / 250 | — | — | — | — | 216 / 1200 | — |
| H2 (`Exposure.lean` 174, root 1) | 2026-12-06T15:21:41Z | 216 / 250 | 175 / 300 | — | — | — | 390 / 1200 | — |
| H3 (`Comm.lean` 55, root 1) | 2026-12-06T15:22:05Z | 216 / 250 | 175 / 300 | 56 / 120 | — | — | 445 / 1200 | — |
| H4 (`Controls.lean` 192, `Search.lean` 63, root 1) | 2026-12-06T15:28:32Z | 216 / 250 | 175 / 300 | 56 / 120 | **256 / 200, cap exceeded** | — | 700 / 1200 | — |

**H4 passed its cap.** `Controls.lean` was written as one file and counted only after it
compiled, not while it was written, so the cap of 200 was crossed without stopping: 256 lines
(`Controls.lean` 192, the search tool `Search.lean` 63, the root module 1); 260 after H5 was
added, the root module having grown to 5 lines; 261 at this revision, after the `Expr.neg` fix,
under the narrow reading; 800 (814 after the fix) counting the modules imported, the root
module's included (above). By the stopping rule,
**H4 is recorded `unknown`** under either reading, as written, and not weakened; what is proven of it is reported
below (the theorems `c1`–`c8` exist and are checked by the kernel). The cap is not raised. No
other hypothesis depends on whether H4 holds: H5 uses definitions of H4's module
(`fnExposedInlined`, `e1`, `e2`, `e6`, `f8`), but none of the theorems `c1`–`c8`.

| After | UTC | H1 | H2 | H3 | H4 | H5 | Package | Oracle |
|---|---|---|---|---|---|---|---|---|
| H5 (`Application.lean` 96, `Main.lean` 72, root 5) | 2026-12-06T15:33:15Z | 220 / 250 | 179 / 300 | 60 / 120 | **260 / 200** | 173 / 250 | 872 / 1200 | 250 / 250 |

The root module grew from 1 to 5 lines (one import per module) when H5 was added; the last row
counts it at 5 toward every hypothesis. The counts at this revision, after the `Expr.neg` fix,
are those of the table in "Counting reading decided after the results" (227, 184, 60, 261, 174;
package 886). The oracle `check_exposure.py` is at its cap of 250
lines, not over it. The package (872 Lean lines then, 886 at this revision) is over the guide of about 600, which is not a
cap. No Lean process exceeded 4 GiB: every one ran under `ulimit -v` of 4 GiB and none failed
(peak resident set sizes in `records/build.json`).

## Outcome

Under the narrow reading of the counting convention, decided after the results (2026-12-07,
above). Under the broad reading used before, every hypothesis was recorded unknown.

| Hypothesis | Outcome |
|---|---|
| H1 the tree is admitted | **proven** (`admits_tree`): `admits_of_evalF32`, `fnAdmits_of_evalF32`, for `Admits` as now defined, with the case `neg` added after the pre-registration (Departures, "`Expr.neg`"); within its cap of 250 lines (227) |
| H2 unexposed means one value | **proven** under its premise `Comm ops` (`admits_unexposed_unique`): `admits_iff_evalF32`, `fnAdmits_iff_evalF32`, in the direction "not exposed ⇒ one value" only, for `Admits` as now defined (with the case `neg`); within its cap of 300 lines (184). For `rne` it rests on H3 |
| H3 `rne` is commutative | **proven**: `rne_comm`, and with it `rne_admits_iff`, `rne_fnAdmits_iff`, H2 for `rne` without the premise; within its cap of 120 lines (60). Not a claim of its own in the manifest: its theorems are named in the evidence of `admits_unexposed_unique` |
| H4 controls | **unknown** by the stopping rule (cap of 200 lines passed: 256 when found, 261 at this revision under the narrow reading; 800 before the `Expr.neg` fix and 814 after it under the broad reading) |
| H5 application | **tested** (`exposure_application`): the generator and the oracle agree on 12 of 12 functions in both readings, 5 exposed, 6 with the `let`s inlined; the oracle's controls 6 of 6 as expected, the mutated oracle disagrees on C4; within its cap of 250 lines (174) |

The criteria are those of section 10 of the pre-registration: H1 would be refuted by the proof
failing for the definitions as written, H2 by an unexposed expression with `Comm ops` where
`Admits` gives another value, H3 by a pair of bit patterns on which `rne.add` or `rne.mul` is not
commutative, H5 by one function on which the generator and the oracle disagree or an oracle
control that does not give its expected result. The statuses are those planned in section 9 for
H1, H2, H3 and H5; H4, planned proven, is unknown. H5 is about the 12 listed functions at this
revision, not a guarantee about other functions. What was checked: `check.sh`, in CI on the pull
request that added the case `neg` and locally after the recount; it passed both times.

## Shown at this revision

These are checked on every run. Under the narrow reading (2026-12-07) those for H1, H2, H3 and H5
are the outcomes above; those for H4 are past its cap and are not claims. (Before 2026-12-07 this
section was titled "Shown at this revision, past the caps (not counted as claims)", and while the
package did not build, before the `Expr.neg` fix, they were not checked.)

- **For H1**: `admits_of_evalF32` and `fnAdmits_of_evalF32` are proven: for every binary32
  interface, the value of the tree (of the function) is admitted by `Admits` (`FnAdmits`).
- **For H2**: `admits_iff_evalF32` and `fnAdmits_iff_evalF32` are proven, under the premise
  `Comm ops`, in the direction "not exposed ⇒ one value"; the converse is not a theorem (C7).
- **For H3**: `rne_comm` is proven on all bit patterns, and with it `rne_admits_iff` and
  `rne_fnAdmits_iff`, the statements of H2 for `rne` without the premise.
- **For H4**: the theorems `c1`–`c8` are proven, kernel-decided (below).
- **For H5**: the generator and the oracle agree on 12 of 12 functions, in both readings, and the
  oracle's controls behave as expected (`records/exposure.json`, compared by `check.sh` on every
  run; below).

By H2 and H3, an unexposed function has one admitted value under `rne`; by H5, at this revision,
the exposed functions among those listed are those of the table below. A statement that relies on
H4 holds only as "assuming H4 (unknown)". (Before 2026-12-07, under the broad reading, every
such statement held only as "assuming Hn".)

Axioms (`Axioms.lean`, 15 theorems, `scripts/check-axioms.py`): `propext`, `Quot.sound`, and for
some `Classical.choice`; `c4` and `c8` none; no `Lean.ofReduceBool`.

## What `Admits` covers

`Admits ops env fenv e v` (`WgslReassociation/Admits.lean`) lets every chain of `+` or of `*`,
flattened through parentheses, be evaluated over any permutation of its terms and any grouping
(`Combines`). It does not cover fusion, rewrites through `-` or `/`, regrouping across `let`,
constant folding in `AbstractFloat`, or the rounding latitude, flushing and the Finite Math
Assumption of WGSL; it is parameterized by one `ops`. That every value it gives is allowed by
WGSL is assumed (`wgsl_reassociation_scope`), read from the paraphrase of § 15.7.5 in
`Evidentc/Target/Wgsl.lean`; the repository holds no verbatim text of § 15.7.5.

## Controls (H4, recorded unknown; theorems proven, past the cap)

The inputs of C1, C2 and C5 were found outside the kernel by `lake exe search` (`Search.lean`,
on `Evidentc.Binary32`), xorshift32 (13, 17, 5) from the seed `0x2545f491`, inputs in `[1, 2)`,
at most `2^20` draws, stopping at the first input whose two values differ
(`records/control-search.json`, compared by `check.sh` on every run).

| Control | Statement (theorem) | Inputs |
|---|---|---|
| C1 | `((r*r)*r)*0.1` is exposed; the tree (`0x3e29079b`) and `(r*(r*k))*r` (`0x3e29079c`) are both admitted and differ (`c1`) | `r = 0x3f974626`, draw 4 |
| C2 | `(l + a*0.1) + b*0.3` is exposed; the tree (`0x3fe93e10`) and `l + (a*k1 + b*k2)` (`0x3fe93e0f`) are both admitted and differ (`c2`) | `l, a, b = 0x3f974626, 0x3fadbbaf, 0x3fd75123`, draw 2 |
| C3 | `a * b` and `a * 2.0` are not exposed; `a * 2.0` admits exactly the tree's value under `rne` (`c3`) | all |
| C4 | `(a + b) * (c + d)` and `(a - b) - c` are not exposed (`c4`) | — |
| C5 | `(a + b) - a` admits only the tree's value, which is not `b` (`c5`): the lavapipe rewrite of the two-sum record is outside `Admits` | `a, b = 0x3fa4b63a, 0x3f9a74ab`, draw 1 |
| C6 | `(a + b) + c` is exposed and admits `1` (`0x3f800000`, the tree) and `1 + 2^-23` (`0x3f800001`) (`c6`) | fixed: `1, 2^-24, 2^-24` |
| C7 | `(x * 1.0) * 1.0` is exposed, but on 8 inputs every admitted value is the tree's (`c7`): exposure does not imply two values. Evidence on these inputs only | a normal value, two subnormals, `±∞`, a NaN with a payload, `-0`, the largest finite value |
| C8 | `let t = a + b; return t + c;` has `fnExposed = false` and `fnExposedInlined = true`; `sqrt((a * b) * c)` is exposed (`c8`) | — |

## Application (H5)

This section reports what is observed at this revision. Under the narrow reading (2026-12-07)
it is the outcome of H5, tested; under the broad reading used before, H5 was past its cap and
this was not a claim. (Before 2026-12-07 this section was titled "Application (H5, recorded
unknown; what is observed, past the cap)".)

The functions examined (`WgslReassociation.examined`): the `Wgsl.F32FnDef`s printed by the
generators of two-sum (3), posterize-f32 (3), f32-transcendentals (4) and
dimensioned-quantities (1), and the shared library's `Evidentc.Ir.Exp.program` lowered by
`toWgsl` (1). `lake exe generate exposure` prints their verdicts and WGSL text;
`check_exposure.py` parses the WGSL text only and computes the verdicts from the definitions of
the pre-registration. Both agree on all 12 (`records/exposure.json`, compared on every run).

| Function | Exposed | Exposed with `let`s inlined | Maximal chains (direct reading, distinct) |
|---|---|---|---|
| two-sum `fast_two_sum_err`, `two_sum_err` | no | no | `+2` |
| two-sum `dekker_two_prod_err` | **yes** | yes | `*2`, `+4` |
| posterize-f32 `posterize` | no | no | `*2` |
| posterize-f32 `floor_of`, `fract_of` | no | no | none |
| f32-transcendentals `log_f32`, `rings_f32` | **yes** | yes (up to `*4`, `+5`) | `*2`, `*3`, `+2`, `+3` |
| f32-transcendentals `sin_f32`, `cos_f32` | **yes** | yes (up to `*4`) | `*2`, `*3`, `+2`, `+3` |
| dimensioned-quantities `rayleigh` | no | **yes** (`*4`: `cse_0 * cse_0` with `cse_0 = λ * λ`) | `*2` |
| shared library `exp_f32` | no | no | `*2`, `+2` |

Coverage (`records/coverage.json`, checked once by hand): the seven `generate` subcommands of
the four experiments that print WGSL print 11 `f32` functions, and the text of each of the 11
examined there was found verbatim in them. `exp_f32` was not compared: it is printed by
exp-f32, which requires mathlib. So the observation is about **the listed functions**, not
about every generated function.

Not examined: experiments that require mathlib (float-float, exp-f32, vector-length,
derive-rayleigh, complex-pairs, wave-grid, log-domain), and the `f32` WGSL of heat-grid,
scalar-params and storage-lowering, which is not printed through `Wgsl.F32FnDef`.

## Records

- `records/build.json`: per package that `check.sh` builds (evident-std, evidentc, two-sum,
  fixed-point, posterize-f32, f32-transcendentals, dimensioned-quantities, this package): the
  command, wall time, peak resident set size (KiB), its method, exit code, toolchain, CPU model,
  logical CPUs, date (UTC), and the revision (null when neither `REVISION` nor `GITHUB_SHA` is
  set). It is the record of one run from a state with no build output, made once and
  committed; `check.sh` does not change it. Each run of `check.sh` writes its own measurements
  to `out/build.json`, which is not tracked, so a warm run neither overwrites the record nor
  changes the working tree.
- `records/control-search.json`, `records/exposure.json`, `records/coverage.json`: above.

## Departures from the pre-registration

- **Lines were not counted while writing.** The lines of each hypothesis were not recorded as
  they were written, so the cap of H4 was found exceeded only after it had been passed.
- **H4 passed its cap** (above); H4 is recorded unknown.
- **The count was corrected three times in review.** The first version of this README counted
  each hypothesis by its own modules only, reported H1–H3 proven and H5 tested, and left the
  reading to the maintainers. Review pointed out that section 11 settles an ambiguous count by
  the larger reading; with the modules each hypothesis imports, H2 (394), H3 (449) and H5 passed
  their caps and were recorded unknown, H1 (220) still within its cap. The first count of H5
  under that reading, 365, added only `Controls.lean`; a further review corrected it to 809, and
  added H4 under the same reading (704). Two reviews then read the root module differently (by
  its own 5 lines, or with the modules it imports); since that reading is ambiguous too, the
  larger count is used: with the root module's imports, every hypothesis passes its cap (737,
  737, 737, 800, 809), and H1 is recorded unknown as well. The maintainers can settle the reading
  later, and the record can be revised then.
- **The counting reading was decided after the results** (2026-12-07): the maintainer settled
  the convention by the narrow reading (above), after the results had been seen. At first the
  outcomes were not changed, since the package did not build; now that it builds again (the
  `Expr.neg` fix, below; `check.sh` passed in CI at commit c322219), H1–H3 are recorded proven
  and H5 tested, and H4 stays unknown, past its cap under either reading. The counts under both
  readings are kept in "Counting reading decided after the results".
- **Placement proposal.** Section 8 proposed the unit `wgsl-reassociation/package` for
  `evidentc-core`. The package requires, by Lake path, the four experiments examined by H5, and
  a shared core may not depend on another experiment beside its own package. A unit of the
  semantics modules alone (`Admits`, `Exposure`, `Comm`) does not avoid this: the closure of a
  unit of modules also starts from the Lake requirements of its experiment's package
  (`docs/placement-policy.md`). So the one unit is **proposed for** `test-infrastructure`, as a
  check applied to the output of other experiments. Moving the semantics into a package of its
  own, which could be proposed for `evidentc-core`, is left to later work. The proposal does not
  use H4: the theorems `c1`–`c8` are not evidence, since H4 is recorded unknown. For the
  criterion `test.negative-controls` of `test-infrastructure`, the basis would be the oracle's
  controls of H5, tested under the narrow reading (2026-12-07): the oracle gives the expected
  verdicts on C1, C2, C4, C6 and C8, and the mutated oracle disagrees on C4. (Under the broad
  reading used before, H5 was unknown, and so was that basis.)
- **Peak resident set size** is measured by `getrusage(RUSAGE_CHILDREN).ru_maxrss`
  (`measure.py`), not GNU time, which the machine did not have.
- **heat-grid, scalar-params and storage-lowering are not required** by the package: they print
  no `Wgsl.F32FnDef`. fixed-point's `firF32Wgsl` is not examined: fixed-point is not in the
  pre-registered list; fixed-point is built only because dimensioned-quantities requires it.
- **C3 shows one value for `a * 2.0` only.** Section 5 asks that `a * b` and `a * 2.0` each have
  exactly one admitted value under `rne`; the theorem `c3` states that both are not exposed, but
  the one-value statement only for `a * 2.0`. The statement for `a * b` was not written.
- **The revision in `records/build.json` is `null`.** Section 12 asks for the revision of the
  repository. The record was made by a local run in which neither `REVISION` nor `GITHUB_SHA`
  was set, and `measure.py` records `null` with that reason rather than guessing one.
- **`check.sh` writes `out/build.json`, not `records/build.json`.** Section 12 says that
  `check.sh` writes `records/build.json`. Writing it on every run replaced the committed record
  of the run from a state with no build output by the timings of a warm run, and changed the
  working tree; so `check.sh` writes its measurements to `out/build.json`, and the committed
  record is that of one run from a state with no build output.
- **The chains of the inlined reading are reported as a set** (`chains_inlined_distinct`), not as
  a list with repetitions: inlining copies each `let` into every use, and the list grows
  exponentially (the first attempt, which printed the full list, ran out of memory after
  `log_f32`). The
  verdict `fnExposedInlined` is the pre-registered definition, evaluated on the inlined tree; the
  set is computed per `let` without copying (`fnChainsInlined`), and the oracle computes it by a
  memoized walk of the shared tree.
- **`fnExposedInlined` is defined in `Controls.lean`**, not `Exposure.lean` as section 8 sketched,
  by the counting rule (the first hypothesis that uses it is H4, through C8). `Comm.lean` holds
  H3 apart from H2 for the same reason.
- **C1–C2 constants**: `k = 0.1` in C1, `k1 = 0.1`, `k2 = 0.3` in C2 (the pre-registration fixed
  `0.1` for C1 only).
- `lake update` was run once to add the path dependencies to `lake-manifest.json`; every package
  is a local path, nothing was fetched.
- **`Expr.neg` (2026-12-07).** The negation `-e` (§ 8.8) was added to the WGSL AST
  (`Evidentc.Wgsl.Expr.neg`) by #459 (negation in the WGSL AST) before this experiment was merged; the experiment was
  written against the AST without it, and did not build on `main` after its merge (the matches
  of `terms_of_admits` and `admits_of_evalF32` missed the case). This change adds the case
  `neg`, mirroring the other unary operators (`sqrt`, `trunc`, `floor`), with the side condition
  of `Expr.evalF32`, which evaluates `.neg a` with no `hasVar` condition: the constructor
  `Admits.neg` (an admitted value `x` of `a` gives `ops.neg x` for `.neg a`, no side condition);
  the case `neg` in `terms_of_admits` (a leaf term), `admits_of_evalF32` and
  `evalF32_of_admits`; and `.neg a` in `exposed`, `chains`, `kindsI` (recursing into `a` with
  no parent chain, as `sqrt`) and `inlineExpr`. Negation is exact and starts no chain, so it
  admits no further value. No statement of a theorem changed; no function examined prints a
  negation, and the records are unchanged. The line counts were recounted after this change, in
  "Counting reading decided after the results". The case `neg` of `Admits` is not in section 3.2
  of the pre-registration, so H1 is shown for `Admits` as now defined.

## Lessons

- Count the lines of each hypothesis as it is written (see "Lines were not counted while
  writing").
- A root module that imports the modules of the hypotheses makes every hypothesis count every
  module once the root module counts toward each of them. A pre-registration should state how
  the root module is counted (its own lines only, or with its imports).

## Not checked

- That WGSL allows every value `Admits` gives: this is assumed (`wgsl_reassociation_scope`, one
  direction only; WGSL also allows values `Admits` does not give, such as fused ones). Also not
  checked: any GPU run; the lavapipe observation of issue #443 ("WGSL lowering theorems evaluate the tree
  as written, but a WGSL implementation may reassociate") is cited, not repeated.
- A bound on `|admitted − tree|` (`reassociation_bound`, unknown, not attempted).
- The functions listed under "Not examined", and `exp_f32` against the text exp-f32 prints.
- That the printer's text parses to the same AST (the oracle parses it, but only the subset used).

## Running

```sh
bash experiments/wgsl-reassociation/check.sh
```
