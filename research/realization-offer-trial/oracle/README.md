# Independent oracles

Written from the two specification texts only (section A, the selection oracle, and section E,
the statement diff), without reading the implementation under test or any other file of the
trial.

| File | What |
|---|---|
| `select_oracle.py` | selection oracle (section A); `python3 -I select_oracle.py` prints the grid |
| `SELECT_SPEC.md` | its interface and the model text it implements |
| `select_selftest.sh` | its self-test: 24 hand-worked cells, plus count, keys, serialization and order of every line |
| `stmtdiff/StmtDiff.lean` | statement diff (section E), `lake env lean --run` |
| `stmtdiff/selftest.sh` | its self-test (needs two built environments and an expected-diff file) |
| `stmtdiff/README.md` | its usage, readings and untested risks |
| `SHA256SUMS` | SHA-256 of every file above |

`compare.py` and its self-test are not here: the specification assigns them to the trial's author.

## Results (run 2026-12-20, Python 3, no Lean)

- `bash select_selftest.sh`: exit 0. 102,400 lines; every line has exactly the 13 keys, is in
  the canonical serialization, and sits at the position given by the nesting order; 24 of 24
  hand-worked cells match byte for byte. The expected lines were written before the oracle was
  first run; the only failure on the first run was the line count (ambiguity A1 below).
- Decision counts over the whole grid: plain: chosen 21,504, duplicateNames 10,240,
  duplicateSubjects 10,240, refused 7,168, tie 1,024, tieBroken 1,024; feasible: chosen 9,792,
  duplicateNames 5,120, duplicateSubjects 5,120, refused 30,400, tie 384, tieBroken 384.
- Power of the self-test (seeded faults in a copy of the oracle, outside this folder; the
  copies are not part of the oracle): 8 of 9 faults are caught: dropping the same-range rule
  of "met", reordering the duplicate checks, using the further requirements in plain mode,
  returning an offer for plain `tieBroken`, ignoring the tie rule, dropping the `unmet` reasons,
  a strict instead of an inclusive hard bound, and ignoring the subject in "reads". The one
  that survives lets a claim with no range cover a requirement with one, or the reverse. This
  is equivalent on this grid: the only claim without a range (K7) has id `scale.reviewed`, and
  the only requirement with that id (R1's) has no range.
- `stmtdiff/`: not run (no Lean toolchain or build available to the author). Its shell
  self-test was exercised with a stub `lake` that prints made-up outputs: with a matching
  expected file it passes all 4 checks, with a wrong one it fails check 4, and with missing
  arguments it prints its usage and exits 2.

## Ambiguities and the readings taken (selection oracle)

- **A1. Number of lines.** The text says "2 × 5 × 4 × 2 × 5 × 256 = 51,200 lines", but that
  product is 102,400, and the grid it defines (2 modes, 5 lists, 4 site sets, 2 requests,
  5 quality requirements, 256 subsets) has 102,400 cells. Reading: the grid definition is
  followed and the program prints **102,400** lines; "51,200" is treated as an arithmetic slip.
- **A2. "unmet:<own id>" in `check`.** `check` is only given for plain `chosen`, and a chosen
  offer has already passed step (3), so its own requirement is always met there and
  `unmet:<own id>` never appears. The rule is still computed as written.
- **A3. Further requirements in plain mode.** They are not used to decide (only the own
  requirement is), but `check` evaluates them against the same claim subset of the cell.
- **A4. Plain `tieBroken`.** `names` holds the tied names, sorted; `offer`, `label` and
  `tieRule` are `null` (literal reading of the `offer` and `tieRule` rules).
- **A5. Duplicates in feasible mode** are looked for among the kept offers only ("two kept
  offers"), so for example L4 with sites `[wgsl]` keeps only `fixed` and has no duplicate.
  `duplicateNames` is decided before `duplicateSubjects`, so L5 (where `direct` repeats a name
  and also a subject) gives `duplicateNames` with `subjects: []`.
- **A6. "Met".** "Some claim C supports it" is existential: C ranges over all supporting
  claims, and it is enough that one of them passes the same-range test. "Every claim that reads
  it over exactly the same range as C" includes C, compares ranges for equality (two absent
  ranges are equal), and does not require the other claims to cover or support. Claims carry
  no assumptions in this grid, so the assumption tests are vacuous but implemented.
- **A7. Hard bound.** "maxError at most b" excludes an offer exactly when maxError > b.
- **A8. `names` for `chosen`** is a one-element list. Sorting of names and subjects is plain
  string order (`"site:label"`).
- **A9. Interface.** The text fixes no command line. The program takes no argument and writes
  to standard output. The interface file is `SELECT_SPEC.md` (the name given in the
  preregistration); the text given to the author says "a SPEC.md". This README is extra.

## Readings taken for the statement diff

See `stmtdiff/README.md`.
