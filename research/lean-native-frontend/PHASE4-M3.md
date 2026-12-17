# Phase 4, M3: from one mathematical model to a Rust run (pre-registration)

Written before any phase-4 M3 code. Results go to `phase4/RESULTS-M3.md`; this file is not
changed after the run starts. A deviation is recorded there, with its reason, and is not
rewritten into this file.

M3 continues phase 3's M3 (`phase3/RESULTS-M3.md`). It is research on this branch only. It
adopts no representation, adds no IR construct, target, public API or dependency, and does not
go through any frontend (A, B or C). It does not overlap the realization-relation work of the
issues on preserving mathematical constraints, closed contract vocabulary and declared realization
relations; it only produces one worked instance that they can cite.

## 1. Fixed

- **The model (R1):** `LeanNativeFrontend.Models.sum4` at `α := Int`, unchanged:
  `((a + b) + c) + d`.
- **The requirements:** `Dom 32` and `Dom 64` from `M3/R2.lean`, unchanged (four inputs and every
  intermediate sum in the signed range). `Meets D r` is unchanged.
- **The realizations:** R2 (one 32-bit word) and R3 (two 32-bit words) from phase 3, unchanged.
- **The existing machinery only:** `Ir.Program`, `Ir.ArrayProgram`, their `eval`, their checks,
  `toRust_eval` / `ArrayProgram.toRust_eval`, and the existing Rust printer. Nothing is added to
  `Evidentc`.

## 2. Questions and pre-registered expectations

| # | Question | Expected | Evidence kind |
| --- | --- | --- | --- |
| Q1 | Boundaries: on inputs at the edges of `Dom 32` and `Dom 64` (each input at min and max; the final sum at min and max; an intermediate sum at min and max), do `r2`/`r3` return `sum4`, and do they return `none` just outside? | yes / yes | proved for the general statement (already); pinned by `decide` or `#guard` on the edge cases |
| Q2 | An input whose four values and final sum fit in 32 bits but an intermediate sum does not (e.g. `2^31-1, 1, -1, 0`): is it outside `Dom 32`, refused by R2, and accepted by R3 with the right value? | outside, refused, accepted | pinned |
| Q3 | Is `Dom 32` stricter than "inputs and final sum fit"? Is R2's word sum nevertheless right on such an input (wrapping cancels)? | stricter: yes. Word sum right: yes (`r2Word_agrees` needs only the final sum) | proved / pinned |
| Q4 | Selection: given a requirement `D`, a choice function returns the one-word realization when `Meets D r2` is proved, else the two-word one when `Meets D r3` is proved, else an explicit refusal. For `Dom 32`, `Dom 64`, and a requirement no realization meets (e.g. inputs in 64 bits with unbounded intermediates), is the choice R2, R3, refusal? | R2, R3, refusal | proved (the refusal case: `¬ Meets` for both, or no proof supplied, stated as such) |
| Q5 | R3 lowered: is there an `Ir.ArrayProgram` (two result words, carry via `select .lt`) that passes the existing check and whose `eval` equals `W2.add` chains, hence agrees with R1 on `Dom 64`? | yes | proved, or reported as the first obstacle |
| Q6 | Rust: does the existing Rust lowering of the R2 `Ir.Program` and the R3 `Ir.ArrayProgram`, compiled by rustc and run on the Q1/Q2 vectors, give the values that the reference `eval` gives? | yes | measured (not proved: `toRust_eval` covers the AST, not rustc) |
| Q7 | What is still missing to derive the intermediate-sum condition from an input range alone (for example, inputs in 30 bits imply `Dom 32`)? | one lemma per input width; stated as remaining if not proved | proved or listed as remaining |

## 3. Markers in the results

Each claim is marked **Proved** (kernel-checked theorem, with axioms listed), **Pinned**
(`decide`/`#guard`/`#guard_msgs` on finitely many cases), **Measured** (a run recorded with its
command and output), **Not connected** (a step that exists but is not linked by a theorem or run),
or **Remaining**.

## 4. Budget and stop rules

- About 300 new lines in `LeanNativeFrontend/M3/` and `phase4/`. Past 450, stop and report.
- If Q5 needs a construct the IR lacks, stop at Q5 and report it as the first obstacle; do not add
  one.
- Q6 runs rustc outside CI on this branch; no workflow change.
- No `sorry`, `native_decide`, `bv_decide` or `grind`. Axioms of every new theorem are pinned with
  `#standard_axioms`.
- An independent review reads the results before they are reported.

## 5. What a negative result means

- Q2/Q3 failing would mean `Dom n` is not the requirement it claims to be.
- Q4 refusing `Dom 32` or `Dom 64` would mean the selection reads something other than the proof
  of `Meets`.
- Q5 failing is a gap in the existing IR for two-word arithmetic, reported, not fixed here.
- Q6 disagreeing would be a printer or rustc mismatch with the reference, and is reported with
  the failing vector.
