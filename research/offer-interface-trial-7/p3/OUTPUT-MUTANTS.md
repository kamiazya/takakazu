# How the outputs of the 18 output mutants are produced (B4)

Section 6.2, B4: "Each output mutant of A1 to A12, O6, O7, O8′ and H1 to H3 differs from the
reference on at least one cell." Section 9 (line 810) counts 18 output mutants. The
preregistration does not say how a mutant's grid output is produced. This file fixes it in P3.
None of it has been elaborated or run.

## The mechanism: wrappers as parameters, no mutated library

The grid printer of B3 (`lean/OfferTrial/T7Grid.lean`, `Grid.cell`) takes the functions it
computes with as one parameter, `Grid.Params`. Its fields are `coverCheck`, `decideFit`, `plan`,
`asks`, `values`, `candidateId`, the order `le` of group I, `selectWith` at `CandidateId` keys,
`collect` (group G's collect step), and a generation `generate` that returns `none` when a cell's
output is not produced.

- **B3** prints with `Params.F`, F's own functions (`mains/T7GridPrint.lean`).
- **Each output mutant** prints with `Grid.params<row>` (`lean/OfferTrial/Out/<row>.lean`,
  `mains/out/<row>.lean`; `O8p` for O8′), one module and one main per row, each importing only
  `Out/Base.lean` and its own row's wrapper. Its fields are the wrapper copies of `Wrappers/`, which
  `tools/identity.py` checks byte for byte against F with the replacement applied. Where the
  mutated function is reached through other functions, the field holds a derived copy (`asksVia`,
  `valuesA8`, `asksO8`, `feasibleProfileO8`, and `asksH3`, `encodeA9`, the A11 chain
  `applyTieA11` … `selectWithA11`, `profileOf`, and the collect chain `withIdVia` … `collectVia`
  in `Out/`), each marked `-- derived` with what differs from F, for the review by hand.
- **No mutated library is built for B4.** Phase M builds the library mutants (section 5.3). Their
  build results do not decide B4.
- **The generation without its proof.** `Offer.generate` passes a proof to `Offer.checkedCode`.
  That proof is false under O6 and O8′ by reading (`CHOICES.md`, item 2). `generateOut fp`
  (`Out/Base.lean`) is F's `generateFrom` and `generate` with the profile `fp`. It returns the code
  of the `.ok` branch of the same `Plan.check`, which is what `checkedCode` returns. Where
  `Plan.check` returns `.error`, F excludes the case by its proof, and `generateOut` returns
  `none`: the cell's `generate` output is **not produced** (`"not-produced"`).

## Groups each mutant produces

A mutant's output is produced only for the groups whose computation the printer's parameters
reach. In the other groups, F's examples (`directAt`, `splitAt`, …) are built with F's functions,
not the mutant's. `tools/project.py` holds this table (`--table` prints it):

| Rows | Groups produced | Through |
| --- | --- | --- |
| A1, A2, H1 (`decideFit`), A3 (`coverCheck`), A4 (`plan?`), A8 (`values`) | F | the entry built in each cell of F |
| A5, A6, A7, H3, O8′ (`asks`, `linkRequirement`, `entryRequirement`) | F and G | the `asks` field, and `generateOut (profileOf asks)` |
| A9 (`siteCode`), A10 (`encode`) | I | `le := natListLe (encode a) (encode b)` |
| H2 (`candidateId`) | I and G | the `CandidateId`s of the four models; in G, `collect := collectVia candidateIdH2` (the field `collect` only: `generate` is not produced) |
| A11 (`least`), A12 (`select`) | S | `selectWithA11`, `selectWithA12` at `CandidateId.order` |
| O6, O7 (`feasibleProfile`) | G | `generateOut feasibleProfileO6`, `…O7` |

**Disclosed for H2.** Group I uses the labels `"a"` and `"b"` only, so H2's change
(`"copy"` only) is not reached there. The cell that reaches it is in group G (`CHOICES.md`,
item 1). Group G reads `Offer.candidateId` in `Offer.collect` (through `Offer.withId`,
`Offer.classify` and `Offer.outcomes`) and in the feasible chain (`Feasible.lean`:167, :218,
:277) and `Offer.generate`. The collect chain is copied with `candidateId` as a parameter
(`collectVia`, `Out/Base.lean`), so H2's `collect` field in group G is produced. The feasible chain
and the generation are not copied with it, so H2's `generate` field is `not-produced` in every
cell and is not compared. The identity control prints with `collect := collectVia
Offer.candidateId`, so the copy is checked against F's `Offer.collect` on every cell of G. The
grid and its labels are not changed. This copy was added after the earlier draft predicted, by
reading, that H2's output could not be produced in G. It repairs a defect of the mechanism, not
a target (`CHOICES.md`, item 1).

## What is compared

For each row R, run 1 does the following:

1. Build `Out/<R>` on its own, then print `mains/out/<R>.lean` on the cell file of B3.
2. Run `tools/project.py R <reference> <mutant> <dir>`. It keeps the groups of the table and
   drops `generate` from both sides where the mutant's is `not-produced`.
3. Run trial 4's `compare.py <dir>/reference.jsonl <dir>/mutant.jsonl`.

The comparison is with **the reference** (section 4.2), as B4 says, not with F's grid.

**Identity control (before the 18 rows).** `mains/out/F.lean` uses F's functions with `generateOut
Offer.feasibleProfile` and `collectVia Offer.candidateId`. Its whole output must equal F's grid (`T7GridPrint`) under `compare.py`
(exit 0). Otherwise the printer is not F's at F's functions. That is a method gap, and B4 is
**Incomplete** (section 6.1a, "Method gap").

## Classification of each output mutant (sections 5.3.3 and 6.1a)

Each failure is put in the first class of section 6.1a whose test it meets.

| What happens for row R | Class (section 6.1a) | B4 for R |
| --- | --- | --- |
| `compare.py` exits 1 with at least one `DIFF` line | — | **differs** (meets B4) |
| `compare.py` exits 0: no produced cell differs | semantic refutation ("an output mutant differs on no cell") | **refuted** |
| `Wrappers/<R>`, `Out/<R>` or `mains/out/<R>.lean` does not elaborate, for a reason that is not a resource pattern below | as a degenerate mutant: "not built, not caught". Trial 4's rule, quoted in section 5.3.3: "A mutation that does not build is recorded as \"not built\", and does not count as caught." | **not caught**, so B4 is **refuted** |
| a cell's output is not produced (`not-produced`, or a group outside the table) | not a class: those cells are not compared. A mutant that differs only where its output is not produced is "not built, not caught" there, by the same rule | as the rows above, on the produced cells |
| a resource pattern below, or the 60-minute limit (section 9) | resource shortage | **Incomplete**, except for O6, O7 and O8′ (B-own rows, section 5.4), where it is **not caught** |
| `project.py` exits 1 (the two files hold different cells), `compare.py` exits 2 | method gap | **Incomplete** |
| the disk floor, a process killed from outside (exit 137 before the limit, or 143; or Lake's "exited with code" 137 or 143), with no other failure evidence (the last fallback), an unavailable input | environment failure | **Incomplete** |

**Not decided by the preregistration (a reading, for review).** Section 6.1a's row "Mutant not
caught" is written for part (a). Section 5.3.3's rule ("not built, not caught") is applied here to
an output mutant whose output cannot be produced. This reading is the stricter of the two
available. The other is Incomplete, as for a method gap.

## Resource patterns (section 6.1a, "Resource shortage"; fixed here)

`run.sh` decides that a failed Lean step was a resource shortage only if its log matches one of
these four extended regular expressions (`grep -E`, `LC_ALL=C`):

```
maximum recursion depth has been reached
\(kernel\) deep recursion detected
\(kernel\) deterministic timeout
\(deterministic\) timeout.*maxHeartbeats|maxHeartbeats.*\(deterministic\) timeout
```

Their sources in Lean 4 v4.36.0 (read in the toolchain's `src/lean/`, not observed in a log):

- `maxRecDepth` in the elaborator: `Init/Prelude.lean`:4991-4994, `maxRecDepthErrorMessage`,
  "maximum recursion depth has been reached" followed by the hint
  "use \`set_option maxRecDepth <num>\` to increase limit".
- The kernel: `Lean/Message.lean`:893, "(kernel) deterministic timeout", and :895, "(kernel) deep
  recursion detected, use \`set_option maxRecDepth <num>\` to increase the limit".
- `maxHeartbeats`: `Lean/CoreM.lean`:643-650, `throwMaxHeartbeat`, "(deterministic) timeout{ at
  \`<module>\`}, maximum number of heartbeats (<n>) has been reached" followed by the note
  "Use \`set_option <option> <num>\` to set the limit.", where `<option>` is `maxHeartbeats` or
  `synthInstance.maxHeartbeats` (`Lean/Meta/SynthInstance.lean`:201). Both match the fourth pattern.

The fourth pattern is matched on the log with each Lean message joined onto one line, because
the option's name is in the note, after a line break. So `run.sh` joins each line onto the one
before when it does not start a new message. A new message is a line that starts with `error: `,
`warning: ` or `info: `, as Lake prints them, or with `<file>.lean:<line>:<col>: `, as `lean`
prints them. The other three patterns are matched line by line.

**The other kernel and compiler limits of v4.36.0.** Section 6.1a's resource class names
`maxRecDepth`, `maxHeartbeats` and wall time only.

- "(kernel) interrupted" (`Lean/Message.lean`:896) is **not** a resource pattern and **not** an
  environment failure. The run ends with a message; no process was killed. Section 6.1a takes the
  first row of its table that matches, in order. Read literally, a negation or a mutant row that
  stops with this message has failed "for any reason other than a resource bound": it is **not
  caught**. F's build stopping with it is a **refutation** of B2 ("F builds"). The earlier draft
  classed it as an environment failure; that is withdrawn.
- "(kernel) excessive memory consumption detected" (`Lean/Message.lean`:894) is **not** a resource
  pattern. Read literally under section 6.1a, it is "a reason other than a resource bound" (the
  bounds named are `maxRecDepth`, `maxHeartbeats` and wall time), so a negation or a mutant that
  fails with it is **not caught**, and B4 or the row is refuted. That is the literal reading.
  Treating it as Incomplete would need the maintainer's decision, and it is not taken here.
- "maximum recursion depth reached in the code generator"
  (`Lean/Compiler/LCNF/Simp/SimpM.lean`:170) is a compiler limit, not the option `maxRecDepth`.
  It is not a resource pattern either, and falls in the next class of section 6.1a.

A kill at the 60-minute limit is found by `step`, not by a pattern: exit 137 with the elapsed
time at the step's limit, and no other failure evidence. An exit 137 before the limit is a kill
from outside, not the limit.

**The classifier and its self-test.** Section 6.1a takes the first matching row of its table
(not caught 2nd, resource shortage 4th, environment failure 5th). A row that is not caught under
one condition stays not caught when another condition is an environment failure. So a kill is
the last fallback, also when the exit code itself is 137 or 143. `run.sh`'s
`classify RC LOG [ELAPSED LEFT]` checks in this order:
1. `ok`: exit 0;
2. `other`: a code above 128 that is not 137 or 143, in the exit code or in the code N of Lake's
   "external command '<cmd>' exited with code N" (`lake/Lake/Util/Proc.lean`:47, :56 in v4.36.0;
   Lake then exits 1 itself). 134 is Lean's own abort ("Stack overflow detected. Aborting."), 139
   a segfault; neither comes from outside. Also `other`: an ordinary error, that is an error
   message that matches no resource pattern and is neither Lake's "exited with code" line nor its
   closing "build failed", or Lean's abort text;
3. `timeout`: exit 137 with ELAPSED at least LEFT, the step's limit (the 60-minute budget);
   ELAPSED is the step's wall time from `date +%s.%N`, compared as a decimal; resource shortage;
4. `resource`: the four patterns above;
5. `killed`: 137 or 143 in the exit code or a Lake code, with no evidence above (SIGKILL, SIGTERM:
   stopped from outside; environment failure);
6. `other`: any other failure.

`other` is read in table order, as below. `classify_selftest` (section 7.1) checks sixteen
hand-written cases:
- "(kernel) interrupted" → `other`;
- the kernel's deep recursion and timeout → `resource`;
- "(kernel) excessive memory consumption detected" → `other`;
- an ordinary error → `other`;
- exit 137 with no time given → `killed`, with the time reached → `timeout`, before it → `killed`;
- exit 143 → `killed`;
- exit 134 with the abort text → `other`; exit 139 → `other`;
- Lake's "exited with code 137" → `killed`; "exited with code 134" → `other`;
- Lake's codes 137 and 134 together → `other`;
- exit 137 with a type error → `other`;
- exit 137 with a resource pattern → `resource`.

`run.sh text` and `run.sh run1` run it. Sixteen inputs, not a proof of the classifier.

## Shared modules: which rows a failure reaches (section 6.1a, read literally)

Most modules belong to one row. A few are shared, and a failure of one of them stops every row
that imports it. No readiness build is added for them: they hold trial definitions, and section
7.2 lists no such step. When a shared module does not build for a reason other than a resource
bound (`run.sh`'s `classify` gives `other`), section 6.1a's table is read in its order:

| Shared module | Rows that import it | Class and outcome when it fails |
| --- | --- | --- |
| `T7ChainLemmas.lean` | the negations `N_O6_SF`, `N_O7_GOS`, `N_O8_SF` (and the review check `T7ChainF`) | each negation does not elaborate, for a reason other than a resource bound: "Mutant not caught", so the pairs (O6, `selectFeasible_ok`), (O7, `generate_own_support`), (O8′, `selectFeasible_ok`) are **not caught** |
| `T7ChainDefs.lean` | the three above, and `Out/Base.lean` | as for `T7ChainLemmas`, and as for `Out/Base` below |
| `WrapperBase.lean` | the negations `N_A6`, `N_A7`; the output mutants A6, A7 (`Out/A6`, `Out/A7`) | the pairs of A6 and A7 are **not caught**; the output mutants A6 and A7 do not build: "not built, not caught", so B4 is **refuted** |
| `Out/Base.lean` | every output mutant (A1 to A12, H1 to H3, O6, O7, O8′) and the identity control `mains/out/F.lean` | the identity control cannot be printed, so B4's method check fails (**Incomplete**, "Method gap"); each of the 18 output mutants is "not built, not caught", which **refutes** B4. Read in table order, the refutation comes first, so B4 is **refuted** |
| `T7Grid.lean` | `Out/Base` and everything above it, and the grid of B3 (`mains/T7GridPrint.lean`) | F's grid cannot be printed: B3 fails as worded ("the grid printed at F equals the reference"), a **refutation** of B3, and B4 as for `Out/Base` |
| `T7Stmt.lean`, `T7SpecDef.lean` | every negation; every `Spec-T`, `Sel_*`, `Eq/*`; IS | the negations and selectivity rows are **not caught**; a `Spec-T` that does not elaborate refutes B5; IS not met is a **method gap** (Incomplete) |

A shared module that stops at a resource bound (`classify` gives `resource`) makes the rows above
**Incomplete**, except the B-own rows O6, O7 and O8′, which are **not caught** (section 5.4). A
process killed from outside, with no other failure evidence (`killed`), is an environment
failure: **Incomplete**. Lean's own abort, a segfault or an ordinary error next to a kill
(`other`) is read in table order, as above.


A failure with any other message is not a resource shortage. Section 6.1a's order applies: "a
message that matches a resource pattern but shows a counterexample is a semantic refutation".
