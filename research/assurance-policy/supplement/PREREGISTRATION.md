# Preregistration (draft): a supplementary trial of the assurance policy

Status: **draft, written after the registered trial's runs and record** (`results/summary.txt`
at `908bb69`), before any file of this supplement exists and before any run of it. Revised after
an independent review (section 13).
Date: 2026-12-21.

This is a new preregistration, narrowed to what the registered trial
([`../PREREGISTRATION.md`](../PREREGISTRATION.md), Amendments 0–3) left open. It does not amend,
replace or re-read any registered prediction, row or verdict. It changes no file of
`research/assurance-policy/` outside `supplement/`, except one appended amendment (section 9),
which registered section 6 requires for a corrected patch.

## 0. What this supplement can and cannot change

It **cannot**:

- change the registered verdict (incomplete) or any registered row. Every result here is
  supplementary, since it is made after the product's grid and the other mutants were seen
  (run 3). In particular it cannot turn the registered verdict into "holds", even if every
  prediction below holds, because:
  - registered P0 asked for the strict view in every cell and did not get it;
  - M2, M4, M10 and M11 stay "not elaborated" in the registered record;
  - the registered stops of runs 1 and 2 stay;
- turn a registered "not observed" into "caught". A new row is reported beside the registered
  one;
- replace run 3 (supplementary, unhashed harness) as the source of any row. Run 3's rows stay as
  recorded. Agreement here with run 3 does not show that run 3's unhashed harness was the
  harness committed here;
- add evidence for P0 through S3. S3's outcome is already shown by run 3 and by the theorem
  `Offer.selectUnder_profile`. S3 adds only a run under a hashed harness (section 3).

It **can**:

- give, for the first time, a run whose every file is committed and hashed before it starts;
- decide supplementary rows for the corrected M2, M4, M10 and M11 (caught, not caught, or not
  elaborated again);
- show, or fail to show, detection power for the reference check, the axiom report's OUTSIDE
  path and the dependency gate;
- show, or fail to show, on the grid the predicted checks that run 3 did not observe: M1 on P2,
  M13 on P4 and M6 on P4.

A corrected mutant that elaborates and is not caught, or a failing cell of S3 on the product, is
reported as a **finding against the design as implemented at T**, with its first cell, although
it cannot change the registered verdict. A predicted check that is not observed is reported as a
**gap of that check's power**, not as a finding against T.

## 1. Fixed inputs

| Name | Value |
| --- | --- |
| T | `f6dfa9cea42aee6228ea9835e89c692baf9d3eb0`, tree `03fd883e331cf04efce00e08d2559e7ceba5306f` (registered Amendment 2) |
| Oracle | `oracle/policy_oracle.py`, SHA-256 `600973868ca83f064d8fa7d5168dd3e6044913a2fb50d01571865642f6d13175` (registered Amendment 1), unchanged |
| Zero copy | `Copy/Path.lean`, SHA-256 `663e3b8bc8c2832d783a537716c8b5b5879e02e044b802fd2bb05428e50bd61d`, unchanged |
| Registered mutants | `Mutants/M1.lean` … `M14.lean`, with the SHA-256 values printed in `results/mutants.txt`, unchanged |
| Grid, subset, fixture | registered section 3 and Amendment 0, unchanged: 637,632 cells; 606,720 cells with two different `D` records; stride 607; 1,000 subset cells; SHA-256 of the subset list `936b2e30bc17eeb3b68b3a6b41a517b5ea173c574233d9f751f3ba0f2d13bad4` |
| S | the commit that adds every file of `supplement/`, `supplement/MANIFEST.sha256` included. The run is made from a clean checkout of S and prints it |

## 2. Files of the supplement (all new, under `supplement/`)

| File | Role |
| --- | --- |
| `PREREGISTRATION.md` | this file |
| `lakefile.toml.in` | a package with path dependencies on the registered package (`..`, its `lakefile.toml.in` copied to `lakefile.toml` as `REPRODUCE.md` says) and on `t`; one `lean_exe` per path below |
| `tools/mutate_supp.py` | the registered patches of M2, M4, M10 and M11 with the corrections of section 4, and the copies SV and RC1–RC5; writes `supplement/Mutants/*.lean` and prints each hunk and hash |
| `tools/Inspect.lean` | the registered `tools/Inspect.lean` with the two changes of section 6.1. The registered file is not changed |
| `tools/compare_supp.py` | the registered `tools/compare.py` with the stop rule of section 5 and the S3 comparison of section 3. The registered file is not changed |
| `tools/predict.py` | the computation of the predicted cells and counts of sections 3 and 5, from the registered oracle only, committed unchanged from the version that produced the values quoted below (SHA-256 `f71ba92e75e0bc0e62712791f5c568ae523b6ed7ba5bfa62c3d18be3ef0dcacb`) |
| `tools/mech.py` | the companion enumeration of the failing cells' records for M1 (section 5), committed unchanged (SHA-256 `1d92457608a03e8f9cbf92fd9702e48b21df83e1c8df98bc38f6162bdf724067`) |
| `tools/Parse.lean` | the parse-only check of section 8.2 |
| `GateControl.lean` | imports `Theorems` and defines `AssurancePolicyTrial.Supp.unused : Nat := 0` (section 6.3) |
| `Main/*.lean` | the grid entries for the paths of section 5, written as `Main/M2.lean` is |
| `check-supp.sh` | the run, in the order of section 7, with `set -uo pipefail` as its second line (no `-e`, section 6.3) |
| `MEASURED.md` | the sizes of section 8.3, measured before S |
| `MANIFEST.sha256` | SHA-256 of every file of `research/assurance-policy/`, registered and supplement |

## 3. S3: the strict view, only where the selection succeeds (post hoc, outcome already known)

**Status.** S3 is post hoc and its outcome is already known.

- Registered P0 asked for `strictView` in every cell (Amendment 1, reading 1).
- At T a refused selection returns no record (`Offer.selectUnder`, `Feasible.lean:631`). The
  design states the strict view only for a selection that succeeds.
- The theorem `Offer.selectUnder_profile` (`Feasible.lean:838`) states part 1 below for every
  input.
- Run 3 compared the strict view in every cell with a record and found no difference. It also
  compared the decision with O12 in every cell, which decides parts 2 and 3.

So S3 cannot fail on the product except through the harness. It is reported as "post hoc;
outcome already shown by run 3 and by `Offer.selectUnder_profile`; adds only the hashed
harness". It is not a reading of P0, and P0's registered row does not change.

**S3, exhaustive.** On the product and on the zero copy, in every cell of the grid and of the
subset:

1. if the oracle's selection (O12) chooses an offer, the path returns a record, and its
   `strictView` is `some []` exactly when every allowed list of the cell's policy is empty;
2. if O12 refuses, the path returns no record. Such a cell is counted as **"no record by
   design"**: neither a pass nor a failure of S3, and its number is printed;
3. a cell where the path returns no record while O12 chooses, or returns a record while O12
   refuses, **fails** S3.

**Predicted, from `tools/predict.py`.** Every value in this table is **calibration**, not a
prediction: each was observed in run 3 (the refused counts directly; the chosen counts as their
complement; 0 failing cells as run 3's result). See section 5 for how the script was written.

| | Grid | Subset |
| --- | --- | --- |
| O12 chooses | 292,248 | 462 |
| no record by design | 345,384 | 538 |
| failing cells | 0 | 0 |

S3 has no "partly held": it holds when it fails in no cell of either path.

**Detection control SV.** SV is the zero copy with one hunk, applied to the `record :=` field of
`AssurancePolicyTrial.Copy.Offer.selectUnder` (`Copy/Path.lean:171`–`173`). The decision call
(`Copy/Path.lean:174`–`178`) is untouched. `C` is `"AssurancePolicyTrial.Copy."`, as in
`tools/mutate.py`.

```python
old = ("      record := selectWithAllowingWith (" + C + "Policy.allowOwn pol) [] q\n"
       "        (List.filterMap (" + C + "Offer.feasibleCandidate\n"
       "          (" + C + "Policy.request pol) b claims available name) offers) })\n")
new = ("      record := ((fun (a : Selection.AllowingRecord) =>\n"
       "          { a with record := { (Selection.AllowingRecord.record a) with profile := some [] } })\n"
       "        (selectWithAllowingWith (" + C + "Policy.allowOwn pol) [] q\n"
       "        (List.filterMap (" + C + "Offer.feasibleCandidate\n"
       "          (" + C + "Policy.request pol) b claims available name) offers))) })\n")
```

The whole value is in parentheses, which reset the layout position (the trap of M2, M4, M10
and M11). Projections are written by name, as the copy does. `Selection.Record.profile` has the
type `Option Assurance.Profile`, so `some []` is well-typed. That is by reading: the
elaboration table decides.

SV runs every cell (no stop rule) and its full subset, with the column `S3`. Predicted from
`tools/predict.py`:

- failing grid cells 245,754: every cell where O12 chooses and the policy is not strict;
- first failing cell 39,853: policy 2 `P(proven, [], fur [h])`, `D`-list (0, 0) =
  `[D(proven, [], direct, full), D(proven, [], direct, full)]`, `R(proven, [])`;
- failing subset cells 388.

Only the grid count (245,754) is a genuine prediction. The first cell (39,853) and the subset
count (388) were not observed for SV. They equal what run 3 observed for M7 on P4, however
(`results/summary.txt`: first grid cell 39853, subset 388). M7 fails on the cells where O12
chooses and the policy is not strict, and these are where SV's comparison starts. So these two
values are labelled near-calibration.

Any other count or first cell means the S3 comparison is not as registered, and the S3 row is
then incomplete. P0 is also expected to fail on SV (strict view). That is reported and not
judged.

## 4. Corrected M2, M4, M10, M11 (after results)

**What the registered elaboration table showed** (`results/elaboration.txt`): M2, M4, M10 and M11
were applied (every hunk matched once, and each hash differs from the zero copy), and each failed
to parse:

| Mutant | Error |
| --- | --- |
| M2 | `Mutants/M2.lean:117:36: unexpected token '('; expected '}'` |
| M4 | `Mutants/M4.lean:76:49: unexpected identifier; expected '}'` |
| M10 | `Mutants/M10.lean:178:76: unexpected token '('; expected '}'` |
| M11 | `Mutants/M11.lean:80:66` and `:104:66: unexpected token '('; expected '}'` |

**Cause.** This is from reading the Lean 4.36.0 parser, confirmed by an independent reading; it
was not shown by a build. A structure instance parses its fields with `sepByIndent`: the
position is set at the first field, and `checkColGe` is applied to each field. An application
argument needs `checkColGt`, and parentheses reset the position.

- In M2, M10 and M11, a field value is an application whose next argument starts on the following
  line, left of the first field's column, so the argument is not read.
- In M4, the second field starts on the following line, left of the first field.

The corrections change only the layout. M2, M10 and M11 get a parenthesised field value. M4 gets
its fields aligned in one column; the parentheses added to its value are harmless and not
needed. No correction changes what the mutation computes. Each corrected mutant is named `M<k>c`
and is reported beside the registered `M<k>`, whose row stays "not elaborated".

**M2c** (hunk 1, the replacement text; `old` unchanged):

```python
# before (registered)
"    let asked := " + C + "Plan.policyRequirements\n"
"      { pol with further := List.map\n"
"          (fun f => { f with allowed := Evidentc.Realization.Policy.ownAllowed pol })\n"
"          (Evidentc.Realization.Policy.further pol) } p l b code\n"
# after
"    let asked := " + C + "Plan.policyRequirements\n"
"      { pol with further := (List.map\n"
"          (fun f => { f with allowed := Evidentc.Realization.Policy.ownAllowed pol })\n"
"          (Evidentc.Realization.Policy.further pol)) } p l b code\n"
```

**M4c** (hunk 1, the replacement text; `old` unchanged):

```python
# before (registered)
"    List.map (fun (r, a) => { toRequirement := r,\n"
"      allowed := a ++ List.flatMap Assurance.Claim.carried (Selection.Candidate.claims c) })\n"
# after
"    List.map (fun (r, a) =>\n"
"      { toRequirement := r,\n"
"        allowed := (a ++ List.flatMap Assurance.Claim.carried (Selection.Candidate.claims c)) })\n"
```

**M10c** (hunk 2, inside the `SELECT_HEAD` replacement; hunks 1, 3 and 4 unchanged):

```python
# before (registered)
"    | r :: _ => { c with claims := List.map (fun k =>\n"
"        if Assurance.Claim.id k == Assurance.Requirement.claim r then\n"
"          { k with subject := some (Selection.Candidate.subject c) } else k)\n"
"        (Selection.Candidate.claims c) }\n"
# after
"    | r :: _ => { c with claims := (List.map (fun k =>\n"
"        if Assurance.Claim.id k == Assurance.Requirement.claim r then\n"
"          { k with subject := some (Selection.Candidate.subject c) } else k)\n"
"        (Selection.Candidate.claims c)) }\n"
```

**M11c** (the constant `RANGE_HALF`, used by both hunks; nothing else changes):

```python
# before (registered)
RANGE_HALF = ("(fun (r : Assurance.Requirement) => { r with domain := Option.map (fun d =>\n"
              "          (⟨List.map (fun vi => (Prod.fst vi, (⟨0, 32767⟩ : Assurance.Interval)))\n"
              "            (Assurance.Domain.constraints d)⟩ : Assurance.Domain))\n"
              "          (Assurance.Requirement.domain r) })")
# after
RANGE_HALF = ("(fun (r : Assurance.Requirement) => { r with domain := (Option.map (fun d =>\n"
              "          (⟨List.map (fun vi => (Prod.fst vi, (⟨0, 32767⟩ : Assurance.Interval)))\n"
              "            (Assurance.Domain.constraints d)⟩ : Assurance.Domain))\n"
              "          (Assurance.Requirement.domain r)) })")
```

**Rules for the corrected mutants.** These are registered section 6, with nothing looser:

- `tools/mutate_supp.py` applies each corrected patch to the zero copy. A hunk that does not
  match exactly once makes the mutant "not applied", and a result that hashes as the zero copy is
  "invalid". Each of these counts as "not elaborated".
- Before S, only the parse-only check of section 8.2 may be run on them. A parse failure found
  there is corrected before S and listed in section 12. After S, the elaboration table decides:
  a corrected mutant that does not elaborate is "not elaborated" again, and **no further
  correction is made under this supplement**.
- The must-fail columns are the registered ones: M2c P0, P3; M4c P0, P2, P3; M10c P0, P5; M11c P0,
  P5. A corrected mutant is caught when one check of its column fails (the registered definition).
  Every check of its column is also reported as observed or not (section 5).
- Each must pass both reference checks of section 6.1 before its grid. A failure makes its row
  incomplete.

## 5. The stop rule, and the checks run 3 did not observe

Run 3 stopped each mutant's grid at the first cell in which any check of its must-fail column
failed (registered Amendment 3, item 2). That rule decides "caught", but it can leave a predicted
check unobserved. This supplement runs more cells, never fewer:

- **Stop rule "all observed".** A path's grid runs in cell order. It stops at the first cell at
  which **every** check of its column has failed at least once in the cells run so far, and
  otherwise it runs every cell. The subset always runs in full.
- **What is reported.** For each check of the column: the first failing grid cell (or "not
  observed in 637,632 cells") and the number of failing subset cells. Also reported: the cell at
  which the registered rule would have stopped. "Caught" is decided at that cell, exactly as
  registered.
- **Paths run under this rule:** M1 (P0, P2), M6 (P0, P4), M13 (P3, P4), M2c, M4c, M10c and M11c.
  SV runs every cell (section 3).

**Predictions, computed before S by `tools/predict.py`.** The script uses only the registered
oracle's rules and cell order, without T. The mutations are modelled by hand from the registered
patches.

**How the script was written, disclosed.**

- `tools/predict.py` was written **after run 3's results had been seen** (`results/summary.txt`,
  with its subset counts and first cells).
- It was run once. It was then edited once, to also count the failing cells of each check. The
  edit did not change the model of any mutation, the selection or any first cell: the first run
  had already printed the same first cells and the same refused counts. It was not revised after
  comparing its output with run 3. The version that was run first was not kept. The hash in
  section 2 is that of the edited version, which produced every value quoted here.
- `tools/mech.py` was written after the first run of `predict.py`, to enumerate the records in
  M1's failing cells. It is unchanged since.
- Both are committed in S unchanged, with the hashes of section 2.

**Calibration and genuine predictions.**

- **Calibration**, values that run 3 observed: M6's P4 on the subset (97); M1's P2 and M13's P4 on
  the subset (0 each); the grid's 292,248 chosen and 345,384 refused cells; the subset's 462 and
  538. They show that the model agrees with run 3 where run 3 has data, and they predict nothing.
- **Genuine predictions**, values that no run has observed: every first grid cell and every grid
  count in the table below, and SV's grid count (section 3). SV's first cell and subset count are
  near-calibration (section 3).

| Path, check | First failing grid cell | Failing grid cells (if run in full) | Failing subset cells |
| --- | --- | --- | --- |
| M1, P2 | 39,883: policy 2 `P(proven, [], fur [h])`, `D`-list (0, 5) = `[D(proven, [], direct, full), D(proven, [h], direct, half)]`, `R(proven, [])` | 144 | 0 |
| M6, P4 | 39,854: policy 2, `D`-list (0, 0) = `[D(proven, [], direct, full), D(proven, [], direct, full)]`, `R(proven, [h])` | 62,127 | 97 |
| M13, P4 | 99,661: policy 5 `P(proven, [h], fur [])`, `D`-list (0, 5), `R(proven, [])` | 336 | 0 |

M1's predicted failing cells include the P2 falsifier "adopted outside the policy's list" (the
own entry `[h]` where the own list is `[]`), which never fired in any registered or run 3 cell.
In the same cells "adopted differs from O9" fires, and P4 is expected to fail as well (the record
adopts `[]`, while `Generated` adopts `[h]`). P4 is not in M1's column, so it is reported and not
judged.

The grid counts are given for completeness only. Under the stop rule, only the first cell is
decided. The registered rule's stops are known from run 3: M1 at 39,853 (P0), M6 at 0 (P0) and
M13 at 19,929 (P3). So the predicted stops under "all observed" are cells 39,883, 39,854 and
99,661.

**Mechanism.** `reads` compares the id and the subject only (`Assurance.lean:1677`–`1678`), and
`adoptedBy` keeps the allowed names carried by **every** claim it reads, whatever its status or
range (limit L4).

- **M1.** Under M1, any read record of the realization's id about the chosen text that carries a
  name of a further list puts that name in the own entry of `Generated.adopted`.
- **M13.** The same holds for the names of `ownAllowed`, which M13's selection does not allow
  and its plan check does.
- **On this grid.** A full-range record about `direct`'s text that carries such a name keeps
  `direct` from being served (O6: every read claim over the serving claim's range must be good).
  In such cells `direct` is not chosen, and nothing is generated for it. A refuted half-range
  record refutes the asked range (O7). So on this grid the failing cells are exactly those with
  a half-range record about `direct`'s text, of status `proven`, `tested`, `assumed` or `unknown`,
  that carries the name. This enumeration is by `tools/predict.py` and its companion count.

**Falsified by** "not observed in 637,632 cells", or another first cell. Either is reported as a
gap of the predicted check's power, or of the model of the mutation. It is not reported as a
finding against T.

## 6. Positive controls

### 6.1 The reference check

The supplement's `tools/Inspect.lean` differs from the registered tool in two ways, fixed now:

1. **Descending by user name.** The walk descends into a constant when its **user name**
   (`privateToUserName?`) starts with `AssurancePolicyTrial`. The registered tool tests the raw
   name (`tools/Inspect.lean:117`), so a private constant of the trial, whose raw name starts with
   `_private`, is not descended into.
2. **A new mode `libs <module>`.** For each copied definition, every constant of the library
   (`Evident.*`, `Evidentc.*`) used directly by a trial constant that the walk reaches must be one
   of the following, fixed now:
   - any constant in the namespace `Evident.Verification.Assurance`;
   - `Evidentc.Level.toStatus`, `Evidentc.Realization.subject`, `Evidentc.Realization.Code.print`,
     `Evidentc.Realization.Plan.code?`, `Evidentc.Realization.Plan.claimRequirement`,
     `Evidentc.Realization.Plan.requirements`, `Evidentc.Realization.Offer.toCandidate`, and
     `Evidentc.Realization.selectWithAllowingWith`. The last is defined at `Select.lean:814`,
     after `end Selection` at `:770`, so it is not under `Selection`;
   - any constructor, projection, recursor, `casesOn`, matcher or instance of a library type.

   Any other library constant fails the mode. This closes the gap left by the registered walk,
   which stops at library constants, so that a counterpart reached through one is not seen.
   `Code.print` is on the list because M10's hunk 1 calls it.

   The list was checked by reading every library name in the zero copy, in every registered and
   corrected hunk, and in SV. There is no other library function among them.

Both modes run before any grid cell, on the zero copy, on every elaborated registered and
corrected mutant, and on SV. **Predicted:** all pass. The registered tool runs `refs` only, and
the supplement's tool runs both `refs` and `libs`.

Control copies are each one hunk on the zero copy. They are built like a mutant and never run on
the grid. Each must be **flagged** by the supplement's tool, in the mode named.

| Control | Injected reach | Must be flagged by | Registered tool, predicted |
| --- | --- | --- | --- |
| RC1 | `Copy.Offer.generateUnder` calls the library's `Plan.checkUnder` | `refs` | flagged |
| RC2 | `Copy.Policy.allowOwn` calls a trial constant whose value is the library's **private** `Policy.allowOwn` (see below) | `refs`, with the private name matched by its user name | flagged |
| RC3 | `Copy.Plan.checkUnder` calls a public trial helper that calls the library's `Plan.policyRequirements` | `refs` | flagged |
| RC4 | as RC3, with the helper `private` | `refs` | **not flagged** (defect 1 above) |
| RC5 | `Copy.Offer.selectUnder` calls the library's `Offer.feasibleCandidates` in place of the inlined `List.filterMap` | `libs` | not flagged (`refs` stops at library constants) |

**How RC2 is built without `open private`.** `open private … from` is Batteries syntax, which T
and the trial do not depend on. Lean core cannot name a private constant of another module in
source. RC2 instead adds, with Lean core's metaprogramming, a trial definition whose value is the
private constant found by its user name:

```lean
open Lean Elab Command in
run_cmd liftCoreM do
  let target := `Evidentc.Realization.Policy.allowOwn
  let found := (← getEnv).constants.fold (init := none) fun acc n ci =>
    if acc.isNone && privateToUserName? n == some target then some (n, ci) else acc
  let some (n, ci) := found | throwError "the private counterpart was not found"
  addAndCompile <| .defnDecl
    { name := `AssurancePolicyTrial.Copy.reachAllowOwn, levelParams := ci.levelParams,
      type := ci.type, value := mkConst n (ci.levelParams.map mkLevelParam),
      hints := .abbrev, safety := .safe }
```

The hunk then replaces the body of `Copy.Policy.allowOwn` with
`AssurancePolicyTrial.Copy.reachAllowOwn pol c`. The walk reaches `reachAllowOwn` (a public trial
name) and then the private constant, whose user name is a counterpart. The same functions are
used by the registered tool (`privateToUserName?`, `getEnv`, `constants.fold`), so they exist in
this toolchain.

`run_cmd` and `addAndCompile` are believed to be in Lean core, but this has not been checked by
a build. The control file is elaborated before S (section 8.2). If neither this form nor
`#eval show CommandElabM Unit from …` with the same body elaborates there, RC2 is dropped
before S. The reason is then recorded in section 12, and the matching of private names is
listed as not tested.

The registered tool is also run on RC1–RC5, and its result is reported. It decides no row. A
control that does not elaborate after S is "not met", and the reference-check row of this
supplement is then incomplete.

### 6.2 The OUTSIDE path of the module-wide axiom report

The registered controls used the single-constant mode (`axiomsOf`). Here the **module-wide**
mode `axioms` is also run on `Evidentc.Realization.Plan` and `Theorems`, in each of the two
scratch copies of the registered controls:

- the proof of `Plan.policyRequirements_strict` replaced by `sorry`;
- the proof replaced by an application of a declared axiom.

In each copy, the report must:

- print `OUTSIDE` on `Plan.policyRequirements_strict`, `Plan.check_eq` and
  `AssurancePolicyTrial.Plan.checkUnder_strict`, with `sorryAx` or with the declared axiom,
  respectively;
- end with a count of at least 3 theorems outside, and exit with status 1.

On the unchanged T, the same command must exit 0 with a count of 0, as in run 3. Anything else
is "not met", and the axiom-report row of this supplement is then incomplete.

### 6.3 The dependency gate, with `pipefail`

`check-supp.sh` starts with `set -uo pipefail`, so the status of `deps … | tee …` is the status
of the query. It does not use `-e`, as the registered script did not. Every step whose expected
outcome is a non-zero exit is called inside `if …; then …; else …; fi`, or guarded with `||`, so
that the expected failure is recorded and the script goes on. These steps are:

- the tamper control;
- the build of a mutant or control that may not elaborate;
- `refs` and `libs` on RC1–RC5;
- `axioms` on the scratch copies;
- the gate query for the unused constant;
- every `compare_supp.py` run on a path that is expected to fail checks.

Before (registered `check.sh:84`–`86`):

```sh
DEPS_OK=0
if lake env lean --run tools/Inspect.lean deps Theorems AssurancePolicyTrial.Plan.checkUnder_strict \
    Evidentc.Realization.Plan.policyRequirements_strict | tee "$R/dependency.txt"; then DEPS_OK=1; fi
```

After (`check-supp.sh`):

```sh
# $1 module, $2 target. Prints the tool's line; returns the tool's status (pipefail).
gate() {
  lake env lean --run supplement/tools/Inspect.lean deps "$1" \
    AssurancePolicyTrial.Plan.checkUnder_strict "$2" | tee -a "$R/dependency.txt"
}
expect() {  # $1 module, $2 target, $3 true|false, $4 expected status
  local out st
  out=$(gate "$1" "$2") && st=0 || st=$?
  [ "$st" = "$4" ] && echo "$out" | grep -qx \
    "AssurancePolicyTrial.Plan.checkUnder_strict uses $2 (transitively): $3; constants reached: [0-9]*"
}
GATE_CTRL=0
if expect GateControl AssurancePolicyTrial.Supp.unused false 1 && \
   expect GateControl Evidentc.Realization.Plan.check_eq true 0; then
  GATE_CTRL=1; echo "gate controls: met (unused: false, status 1; used: true, status 0)"
else echo "gate controls: NOT met"; fi
DEPS_OK=0
if [ "$GATE_CTRL" = 1 ] && expect Theorems Evidentc.Realization.Plan.policyRequirements_strict true 0; then
  DEPS_OK=1
fi
```

A crash, a missing module or a usage error (status 2) fails the gate control: it needs the exact
`false` line and status 1. The positive twin needs the exact `true` line and status 0. If
`DEPS_OK` is not 1, the axiom controls of 6.2 and of registered section 6 are not run and are
reported as not met, as registered.

## 7. Order of the run

`check-supp.sh` runs from the commit S.

0. **Preconditions (not part of the run; section 8.1).** Stop unless all of these hold, and print
   each value:
   - `git status --porcelain research/assurance-policy` is empty;
   - `sha256sum -c supplement/MANIFEST.sha256` passes;
   - T's worktree is T and clean;
   - the free disk space is at least the bound of section 8.3, computed from `MEASURED.md`.

   Then print `git rev-parse HEAD`, the manifest's own SHA-256 and the tool versions.
1. **The run begins here.** Oracle: hash, tamper control and self-test (registered step 1,
   unchanged).
2. Build T and the packages, one at a time. Module `.olean` files only: no executable yet.
3. Run `mutate_supp.py`, then write the elaboration table of M2c, M4c, M10c, M11c, SV and RC1–RC5,
   before any grid cell.
4. Reference checks: `refs` with both tools, and `libs` with the supplement's tool (6.1). Then the
   dependency gate and its controls (6.3).
5. Axiom report on T, then the registered axiom controls and the module-wide controls of 6.2. One
   scratch copy exists at a time, and each is deleted before the next.
6. Product and zero copy: build both executables, then run every grid and subset cell. Compare
   with the oracle and with each other (`pathsDisagreeOn`, on the grid and on the subset), and
   evaluate S3 on both. Delete both executables.
7. For each path in the order SV, M1, M6, M13, M2c, M4c, M10c, M11c (each elaborated one): build
   its executable, run its grid (SV in full; the others under the rule of section 5), run its
   full subset, then delete the executable.
8. Print every row of section 10 from the step outputs, by a script committed in S. "Incomplete
   rows" lists every row whose method was not met, including a mutant or control that did not
   elaborate and a failed reference check. The registered script did not list those.

The registered steps 6 (P1b) and 7 (guards and twins) are not rerun, and their rows stay as
recorded.

## 8. Run discipline

### 8.1 When the run begins, and what counts

- **The run begins when step 1 starts.** A refusal at step 0 is not a run: it changes nothing and
  may be repeated after the cause is removed, provided no file under `research/assurance-policy/`
  is changed. A change there is a new S.
- **The first run is registered.** Any later run is supplementary to this supplement and changes
  none of its rows.
- **Everything is committed and hashed before the run.** Every file of the supplement, and the
  manifest of every file of `research/assurance-policy/`, is in S. The script prints
  `git rev-parse HEAD`, the manifest's SHA-256 and every file's hash into the log. No file is
  edited between S and the run.
- **Detached from the start.** The run is started once, detached from the experimenter's tool and
  terminal, for example `setsid nohup ./check-supp.sh > /dev/null 2>&1 < /dev/null &`, with its
  PID written to `supplement/results/run.pid`.
  - It is never started as a background task of the tool. Run 1 of the registered trial was
    stopped because such a task is stopped after two hours.
  - The script writes its own log, named with the commit and the start time, so no run overwrites
    another's log.
- **A stop needs a recorded reason.** Before stopping the run, the operator appends to
  `supplement/results/stops.md` the time, the step reached, what had been seen, and the reason.
  The script's `trap` writes the signal and the step into its log. A stopped run's rows are
  incomplete, and a restart is a supplementary run.
- **Strict counting.** As registered and nothing looser:
  - a corrected mutant or a control that does not elaborate after S counts neither as caught nor
    as missed;
  - a row without its method is incomplete;
  - there is no "partly held";
  - a narrower reading formed after a result is labelled post hoc and replaces no row.

### 8.2 Allowed before S (none of it is a run)

Each of the following may be done before S. Its outcome may lead to a change before S, and every
such change is listed in section 12.

1. Build T and the registered package (as for run 3), and measure the sizes of section 8.3.
2. A **parse-only** check of every new Lean file (M2c, M4c, M10c, M11c, SV, RC1–RC5 and
   `GateControl`) with `tools/Parse.lean`. It loads the parser tables of the imports, parses each
   command, and elaborates nothing. A parse failure is fixed before S. Whether a file elaborates
   is not checked here, except for item 3.
3. **Elaboration of the control files only**: RC1–RC5 and `GateControl`, without running either
   inspection tool on them. This is to find before S that a control cannot be built (for example
   RC2's form).
4. `tools/predict.py`, which reads only the registered oracle.

Not allowed before S: the elaboration table of the corrected mutants and SV, either inspection
mode on any copy, any grid or subset cell, and any comparison.

### 8.3 Disk

A start that fails for lack of space would spend the registered run, so the space is a
precondition.

**Measured before S, recorded in `MEASURED.md`:**

- `B_T`: T's `.lake/build`, after building T;
- `B_P`: the registered package's `.lake`, after building `Harness.Grid` and one grid executable;
- `E`: the size of one grid executable;
- `C`: one scratch control copy (a copy of T's `.lake/build/lib/lean`, plus the recompiled
  `Plan` and `Theorems`);
- `L`: the largest harness output line over the first 2,000 cells of one path.

The last of these comes from the harness's own self-cases. If that is not possible without
running cells, `L` is taken as 8 KB, about three times the oracle's largest line of 3,489 bytes.
That oracle measure was taken before S, from 640 lines spread over the grid; their mean is
2,597 bytes.

**Bound.** The grid chunks in flight are at most `4 · W · X` chunks, each of `⌈19,926 / W⌉`
lines. Here `W` is the number of workers per path, `X` the number of paths compared at once (2
in step 6, 1 in step 7), and 4 is the three chunks ahead of `Worker`'s semaphore plus the one
being read. This is `G ≤ 4 · X · 19,926 · L` bytes, about 0.64 GB for `X = 2` and `L = 4` KB.
Step 0 requires a free space of at least

`B_T + B_P + 2·E + C + G + (size of the supplement's module builds, measured) + 1 GB`.

**Cleanup order.**

- At most two grid executables exist at once (step 6). In step 7 each executable is deleted after
  its subset.
- One scratch control copy exists at a time.
- Chunks are deleted once compared (registered behaviour).

At the time this draft was written, the machine had about 0.36 GB free and no built T. On those
numbers the run cannot start, and step 0 would refuse.

## 9. The amendment appended to the registered preregistration

Registered section 6 requires that a patch corrected after the elaboration table be stated by an
amendment marked "after results", stating what the table showed and the patch before and after.
The amendments rule also asks for its reason. The following is appended to `../PREREGISTRATION.md`,
and it is the only change to a registered file.

> ### Amendment 4 (2026-12-21, after results)
>
> **Reason.** The registered patches of M2, M4, M10 and M11 applied but did not parse, because of
> the layout of their own text. A structure-instance field, or a field value's next argument,
> starts on a following line left of the first field's column. This is a layout defect only. The
> corrections change no computation of any mutant.
>
> **What the elaboration table showed** (`results/elaboration.txt`): M2, M4, M10 and M11 applied
> and not elaborated, with the errors `M2.lean:117:36` and `M10.lean:178:76` "unexpected token
> '('; expected '}'", `M4.lean:76:49` "unexpected identifier; expected '}'", and `M11.lean:80:66`
> and `:104:66` "unexpected token '('; expected '}'".
>
> **The patches before and after**, as replacement texts of `tools/mutate.py`:
>
> - M2, hunk 1: `{ pol with further := List.map …` and `… (Evidentc.Realization.Policy.further
>   pol) }` become `{ pol with further := (List.map …` and `… (Evidentc.Realization.Policy.further
>   pol)) }`.
> - M4, hunk 1: `List.map (fun (r, a) => { toRequirement := r,` / `allowed := a ++ …` becomes
>   `List.map (fun (r, a) =>` / `{ toRequirement := r,` / `allowed := (a ++ …) })`, with both
>   fields in one column.
> - M10, hunk 2: `{ c with claims := List.map (fun k => … (Selection.Candidate.claims c) }`
>   becomes `{ c with claims := (List.map (fun k => … (Selection.Candidate.claims c)) }`.
> - M11, `RANGE_HALF`: `{ r with domain := Option.map (fun d => … (Assurance.Requirement.domain
>   r) }` becomes `{ r with domain := (Option.map (fun d => … (Assurance.Requirement.domain r)) }`.
>
> The full strings are in section 4 of `supplement/PREREGISTRATION.md` and in
> `supplement/tools/mutate_supp.py`, whose SHA-256 is in `supplement/MANIFEST.sha256` at the commit
> S that adds this amendment.
>
> The corrected mutants M2c, M4c, M10c and M11c are reported there, beside the registered ones,
> whose rows stay "not elaborated". Their results are supplementary. This amendment changes no
> prediction, falsifier, control, row or verdict of this trial.

## 10. Rows reported

| Row | Kind | Beside which registered or run 3 row |
| --- | --- | --- |
| M2c, M4c, M10c, M11c: elaborated; caught; each check of the column observed or not | exhaustive | M2, M4, M10, M11 "not elaborated" |
| S3 on the product and the zero copy, with the "no record by design" counts | exhaustive; post hoc; outcome already shown by run 3 and by `Offer.selectUnder_profile`; adds only the hashed harness | P0 (strict view) |
| SV control, with its count and first cell | control | none (new) |
| M1/P2, M6/P4, M13/P4 on the grid, with first cells | exhaustive | the run 3 mutant table |
| Reference check: `refs` (both tools) and `libs`; RC1–RC5 | control | reference check (registered: incomplete; run 3: passes, power not shown) |
| Module-wide axiom report, OUTSIDE path | control | axiom report |
| Dependency gate and its two controls | control | dependency check (registered: incomplete) |
| Zero copy against the product, grid and subset | control | zero copy (run 3: grid only). Agreement does not show that run 3's harness was this one |
| Private-name matching of `refs` | control (RC2) | if RC2 is dropped before S: reported as "private-name matching: not tested" |

**What stays open after this supplement, whatever its result:**

- P1b and the guards, which are not rerun;
- V0, P1d (ii), and the check of the unreachable branch of `generateUnder`, none of which has a
  positive control;
- `pathsDisagreeOn`, which has no positive control except the zero-copy comparison itself;
- the witnesses of M1 (E6) and M12 (E2 through `checkUnder`), which stay as recorded;
- the hard constraints of `Quality.Requirement`, which the fixture does not exercise
  (`hard := []`);
- RC2, if it is dropped before S (section 6.1);
- everything outside the grid.

## 11. Cost

From run 3 (Lean 4.36.0, `LEAN_NUM_THREADS=1`):

- the product and the zero copy over the full grid, with two harness processes each, took 3 h 59 min
  (02:19:41 to 06:18:25). That is about 8 process-hours per path per full grid, or about 45 ms per
  cell, as Amendment 3 measured;
- a subset takes about a minute;
- the elaboration, reference, axiom and statement steps took under two minutes together.

| Part | Planned wall time (4 processes) | Worst case |
| --- | --- | --- |
| building T and the registered package (before S, as part of measuring) | not measured here | — |
| steps 1–5, with about ten new module builds and four scratch compilations | 30–60 min | 1 h |
| step 6: product and zero copy, full grid and subset | 4 h | 4 h |
| step 7: SV, full grid | 2 h | 2 h |
| step 7: M1, M6, M13, predicted to stop at cells 39,883, 39,854 and 99,661 | about 40 min | 6 h (each runs every cell) |
| step 7: M2c, M4c, M10c, M11c | 8 h (planned as the full case) | 8 h |
| **total** | **about 15 h** | **about 21 h** |

The M2c–M11c row is planned at 8 h because nothing predicts that every check of their columns
fails early. In particular, M4c's P2 rests on the falsifier whose power is not yet shown.

In process-hours: about 58 planned and 80 at most. Disk: section 8.3.

## 12. Changes made before S

Empty in this draft. Every change made after a check of section 8.2 is listed here before S,
with the check that led to it.

## 13. Changes after review

An independent review asked for the following changes before S.

- **B1.** RC2 no longer uses `open private … from` (Batteries). It uses Lean core metaprogramming
  to define a trial constant whose value is the private counterpart. If that does not elaborate
  in the check before S, RC2 is dropped with a recorded reason (6.1).
- **B2.** `Evidentc.Realization.Code.print` is added to the `libs` list, which M10's hunk 1 needs.
  - The list is written as full names.
  - The reviewer read `selectWithAllowingWith` as being under `Selection`. At T it is
    `Evidentc.Realization.selectWithAllowingWith`: it is defined at `Select.lean:814`, after
    `end Selection` at `:770`. It is listed under that name.
  - Every hunk, SV and the zero copy were read for library names.
- **B3.** SV is an exact patch with `old` and `new` strings. It applies to the record field, with
  the pair from `selectFrom` untouched, and its whole value is parenthesised (section 3).
- **B4.** The gate control requires the exact `false` line and status 1, and a positive twin
  requires `true` and status 0. `set -uo pipefail` is the script's second line (6.3).
- **B5, B6.** Disk:
  - the sizes are measured before S, recorded and made a precondition;
  - the cleanup order and the bound on chunks are given (8.3);
  - the run begins at step 1, and a refusal at step 0 may be repeated;
  - a parse-only check, and elaboration of the control files only, are allowed before S
    (8.1, 8.2).
- **B7.** The subset hash is written in full, and the predictions come from `tools/predict.py`:
  - the first cells of M1/P2, M6/P4 and M13/P4, with their indices;
  - the counts for SV and S3, of which SV's count is checked by running SV over every cell.
- **B8.** The mechanism is widened: any read record of the id about the text that carries the
  name, of any status. The reviewer's further examples with a full-range record about `direct`
  do not fail on this grid, because O6 then keeps `direct` from being chosen. The text states the
  exact set for this grid (section 5).
- **B9.** S3 is labelled as post hoc with its outcome already known (sections 0, 3 and 10).
- **B10.** Amendment 4 states the reason, the table, the patches before and after, and the date
  (section 9).
- **B11.**
  - "Finding against the design as implemented at T".
  - M2c–M11c are planned at 8 h, and the costs are revised.
  - A note on the zero-copy row.
  - Step 4 now reads "`refs` with both tools; `libs` with the supplement's".

### Changes after the re-review

- **R-B1.** The script uses `set -uo pipefail`, without `-e`, as the registered script did. Every
  step whose expected outcome is a non-zero exit is guarded with `if` or `||`, and those steps are
  listed (6.3).
- **R-B2.** It is disclosed that `predict.py` was written after run 3's results were seen, and
  that it was edited once to add counts, but not revised against run 3 (section 5).
  - The run-3-observed values are marked as calibration: M6's subset 97, M1's and M13's subset 0,
    292,248 and 345,384, and 462 and 538.
  - The rest are marked as genuine predictions. SV's first cell (39,853) and subset count (388)
    are marked as near-calibration, since they equal run 3's observed values for M7 on P4.
  - M1's predicted cells include the P2 falsifier "adopted outside the policy's list", which never
    fired before.
- **R-B3.** `predict.py` and `mech.py` are committed unchanged under `supplement/tools/` in S,
  with their SHA-256 values (section 2).
- If RC2 is dropped before S, section 10 reports "private-name matching: not tested".
