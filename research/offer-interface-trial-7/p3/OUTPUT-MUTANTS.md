# How the outputs of the 18 output mutants are produced (B4)

Section 6.2, B4: "Each output mutant of A1 to A12, O6, O7, O8′ and H1 to H3 differs from the
reference on at least one cell." Section 9 (line 810) counts 18 output mutants. The
preregistration does not say how a mutant's grid output is produced. This file fixes it in P3.
None of it has been elaborated or run.

## The mechanism: wrappers as parameters, no mutated library

The grid printer of B3 (`lean/OfferTrial/T7Grid.lean`, `Grid.cell`) takes the functions it
computes with as one parameter, `Grid.Params`. Its fields are `coverCheck`, `decideFit`, `plan`,
`asks`, `values`, `candidateId`, the order `le` of group I, `selectWith` at `CandidateId` keys,
and a generation `generate` that returns `none` when a cell's output is not produced.

- **B3** prints with `Params.F`, F's own functions (`mains/T7GridPrint.lean`).
- **Each output mutant** prints with `paramsOf <row>` (`lean/OfferTrial/T7Out.lean`,
  `mains/T7OutPrint.lean`). Its fields are the wrapper copies of `T7Wrappers.lean`, which
  `tools/identity.py` checks byte for byte against F with the replacement applied. Where the
  mutated function is reached through other functions, the field holds a derived copy (`asksVia`,
  `valuesA8`, `asksO8`, `feasibleProfileO8`, and `asksH3`, `encodeA9`, the A11 chain
  `applyTieA11` … `selectWithA11`, `profileOf` in `T7Out.lean`), each marked `-- derived` with
  what differs from F, for the review by hand.
- **No mutated library is built for B4.** Phase M builds the library mutants (section 5.3). Their
  build results do not decide B4.
- **The generation without its proof.** `Offer.generate` passes a proof to `Offer.checkedCode`.
  That proof is false under O6 and O8′ by reading (`CHOICES.md`, item 2). `generateOut fp`
  (`T7Out.lean`) is F's `generateFrom` and `generate` with the profile `fp`. It returns the code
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
| H2 (`candidateId`) | I | the `CandidateId`s of the four models |
| A11 (`least`), A12 (`select`) | S | `selectWithA11`, `selectWithA12` at `CandidateId.order` |
| O6, O7 (`feasibleProfile`) | G | `generateOut feasibleProfileO6`, `…O7` |

**Disclosed for H2.** Group I uses the labels `"a"` and `"b"` only, so H2's change
(`"copy"` only) is not reached there. The cell that reaches it is in group G (`CHOICES.md`,
item 1). Group G reads `Offer.candidateId` in `Offer.collect`, `Offer.feasibleCandidates`,
`Offer.selectFeasible` and `Offer.recordOf`. P3 does not copy those with `candidateId` as a
parameter, so H2's G output is not produced. By the rules below, H2 is then predicted
**not caught** by this mechanism. That is a reading, not a result. Copying the collect and
feasible chains with `candidateId` as a parameter would produce it. That is not written here,
since the brief asks for the minimal mechanism, and it is listed under "Open" in `README.md`.

## What is compared

For each row R, run 1 does the following:

1. Print `T7OutPrint R` on the cell file of B3.
2. Run `tools/project.py R <reference> <mutant> <dir>`. It keeps the groups of the table and
   drops `generate` from both sides where the mutant's is `not-produced`.
3. Run trial 4's `compare.py <dir>/reference.jsonl <dir>/mutant.jsonl`.

The comparison is with **the reference** (section 4.2), as B4 says, not with F's grid.

**Identity control (before the 18 rows).** `T7OutPrint F` uses F's functions with `generateOut
Offer.feasibleProfile`. Its whole output must equal F's grid (`T7GridPrint`) under `compare.py`
(exit 0). Otherwise the printer is not F's at F's functions. That is a method gap, and B4 is
**Incomplete** (section 6.1a, "Method gap").

## Classification of each output mutant (sections 5.3.3 and 6.1a)

Each failure is put in the first class of section 6.1a whose test it meets.

| What happens for row R | Class (section 6.1a) | B4 for R |
| --- | --- | --- |
| `compare.py` exits 1 with at least one `DIFF` line | — | **differs** (meets B4) |
| `compare.py` exits 0: no produced cell differs | semantic refutation ("an output mutant differs on no cell") | **refuted** |
| `T7Out.lean` or `T7OutPrint` does not elaborate for R's parameters, for a reason that is not a resource pattern below | as a degenerate mutant: "not built, not caught". Trial 4's rule, quoted in section 5.3.3: "A mutation that does not build is recorded as \"not built\", and does not count as caught." | **not caught**, so B4 is **refuted** |
| a cell's output is not produced (`not-produced`, or a group outside the table) | not a class: those cells are not compared. A mutant that differs only where its output is not produced is "not built, not caught" there, by the same rule | as the rows above, on the produced cells |
| a resource pattern below, or the 60-minute limit (section 9) | resource shortage | **Incomplete**, except for O6, O7 and O8′ (B-own rows, section 5.4), where it is **not caught** |
| `project.py` exits 1 (the two files hold different cells), `compare.py` exits 2 | method gap | **Incomplete** |
| the disk floor, a killed process, an unavailable input | environment failure | **Incomplete** |

**Not decided by the preregistration (a reading, for review).** Section 6.1a's row "Mutant not
caught" is written for part (a). Section 5.3.3's rule ("not built, not caught") is applied here to
an output mutant whose output cannot be produced. This reading is the stricter of the two
available. The other is Incomplete, as for a method gap.

## Resource patterns (section 6.1a, "Resource shortage"; fixed here)

`run.sh` decides that a failed Lean step was a resource shortage only if its log matches one of
these two extended regular expressions (`grep -E`, `LC_ALL=C`):

```
maximum recursion depth has been reached
\(deterministic\) timeout.*maxHeartbeats|maxHeartbeats.*\(deterministic\) timeout
```

The second pattern is matched on the log with each Lean message joined onto one line. Lean 4
v4.36.0 prints the heartbeat message as `(deterministic) timeout at <place>, maximum number of
heartbeats (<n>) has been reached`, followed by the hint `Use \`set_option maxHeartbeats <num>\``.
So `run.sh` joins each line onto the one before when it does not start a new message. A new message is a line that starts with `error: `, `warning: ` or `info: `, as Lake prints them, or with `<file>.lean:<line>:<col>: `, as `lean` prints them. These
message texts are read from memory of Lean's sources and have not been checked against v4.36.0
here.

A failure with any other message is not a resource shortage. Section 6.1a's order applies: "a
message that matches a resource pattern but shows a counterexample is a semantic refutation".
