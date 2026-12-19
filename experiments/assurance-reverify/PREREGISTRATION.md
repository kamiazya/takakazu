# Preregistration: the assured-selection path re-verified on the assurance model of `main`

Written before any code of this experiment and before any scenario is evaluated on the model
of `main`. Later edits are appended under "Amendments" with a reason; the text above them is not
rewritten, and no prediction, falsification condition or control is relaxed after a result.

## Fixed commits

- `main`, the model under test: `e4d2205` (feat(backend): static counts of a program, derived
  from its operations). It contains the requirements that name allowed assumptions, the plain
  check without assumptions, subjects, input ranges (with the same-range reading and
  well-formed ranges), and derivation under named assumptions.
- The earlier research path, read and not modified: the research branch of the assured
  selection at `d2e097d`, whose path is built on the snapshot `1cf179a` of the assurance model,
  and the requirement-driven selection at `7de6e60`. Their branches and records are not edited.
- Realizations (`Evident.Computation.Realization`) and quality selection
  (`Evident.Computation.Quality`) are not on `main`. They are copied, as of `d2e097d`, into this
  experiment, with their origin noted, and are not taken as the product's.

## Question

When the path from a request to code of the assured-selection research is connected, through a
research adapter only, to the assurance model as it is on `main` (and not to the snapshot it was
written against), which outcomes stay the same, which change, and is every change one that a
merged change of the model intends?

## Method

1. Copy the path's modules from `d2e097d` into this experiment, renaming the namespaces
   (`Evidentc.Realization` to `AssuranceReverify.Path`, `Evident.Computation` to
   `AssuranceReverify.Computation`). No logic of the path is changed, except where the model's
   types or theorems changed and the copy does not compile; each such edit is listed.
2. Rewrite the adapter to the types of `main`. It still defines no rule that decides support,
   cover, allowed assumptions, applicable refutations or well-formed ranges.
3. Keep the pinned texts of the scenarios from `d2e097d` as the old snapshot. Build against
   `main`; each pin that fails is a difference. Re-pin with the new text and record each
   difference in the table of the README, classified as intended (naming the merged change
   that causes it) or unexpected.
4. Add the new cases below, each with the outcome predicted here, pinned by `#guard`.
5. Run the printed Rust against the oracle of the earlier experiment (copied), which computes
   `7 * x // 10` itself and does not read the Lean development.

The old form of the check, for the new cases only, is computed by a reference copy of the
snapshot's `holdsAllowing` (form A: some claim supports, every supporting claim reaches the
level and carries only allowed assumptions, every applicable refutation is at least the level).
It is used to print the old verdict beside the new one and decides nothing.

## Predictions

Each is falsified by the observation named after it.

P0.1 (existing scenarios). Every scenario of `d2e097d` (S1-A ... L4, 34 labels) gives the same
   outcome (code or refusal, and the chosen candidate) on `main`, except F. Every pinned record
   text is the same character for character, except F and texts that print a Lean name with the
   namespace renamed.
   Falsified by any other scenario whose outcome or record text changes.

P0.2 (scenario F, rule C). F (two claims of `direct` with one key: proven over the range asked,
   tested over a wider range) changes from `split` (with `direct` excluded: "a claim that applies
   is tested") to `direct`, decided by divisions, with the code of `direct`. Cause: the
   same-range reading of #799.
   Falsified if F still excludes `direct`, or if anything else about F changes beyond the lines
   that follow from `direct` being admissible.

P0.3 (six repaired counterexamples). Each of the six repaired inputs of `d2e097d` stays repaired
   on `main`: H1 (generator supplied by the request: type error), H2 (function name injection:
   refusal, no code), L1 and L2 (level `refuted` or `unknown` asked: type errors), L4 (a further
   requirement at `refuted`: type error; at `proven` with a refuted claim: refusal), E1 (a
   one-point range: the bound is unprovable; with honest bounds, refusal), C4c6 (colliding
   measurement condition: undetermined, no code). They are kept as permanent regression tests
   (`#guard_msgs` of the errors, `#guard` of the outcomes).
   Falsified by any of them giving code, or a pinned error not being raised.

P0.4 (theorems). Every theorem of the path of `d2e097d` is proved again on `main`, with the
   axioms `propext`, `Classical.choice` and `Quot.sound` only, except `run_supporting` (every
   claim that supports the requirement on the chosen claim reaches the level and carries only
   allowed assumptions), which is false on `main` under rule C, F being the counterexample. It is
   replaced by a statement over the claims over the witness's range. The adapter's
   `Satisfied.supporting` is likewise not provable.
   Falsified if `run_supporting` is still provable as stated, or if another theorem of the path
   cannot be proved again with the same statement.

P0.5 (combinations of subject, range and named assumption). On one requirement (the claim of
   `direct`, proven, over `x` in `[0, 65535]`, about the printed code of `direct`, allowing
   `no-overflow`), one claim of that id, for each of 2 subjects (own code, the code of `split`) x
   4 ranges (`[0, 613566756]` covering; `[0, 1000]` narrower; `[70000, 80000]` disjoint; `x` in
   `[0, 70000]` and `x` in `[0, 65535]` together, not well-formed) x 3 assumption sets (none;
   `no-overflow`, allowed; `no-panic`, not allowed): 24 cases. Predicted: satisfied exactly in the
   2 cases (own subject, covering range, no assumption or the allowed one). The old form gives
   the same, except own subject with the not-well-formed range and an allowed or no assumption,
   which it satisfies (2 cases): intended, #799 (well-formed ranges).
   Falsified by any other case satisfied, or either of the 2 predicted ones not satisfied.

P0.6 (pairs of records, rule C). With the same requirement and no assumption allowed but
   `no-overflow`:
   - W1: proven over the asked range and tested over the same range: refused, old and new;
   - W2: proven over the asked range and tested over a wider range (scenario F's pair):
     satisfied on `main`, refused by the old form (intended, #799);
   - W3: proven over a wider range and tested over the asked range: satisfied on `main`,
     refused by the old form (intended, #799);
   - W4: proven over the asked range and, over a wider range, a proven claim under `no-panic`
     (not allowed): satisfied on `main`, refused by the old form (intended, #799);
   - W5: proven over the asked range and refuted over `[60000, 70000]` (overlapping): refused,
     old and new;
   - W6: proven over the asked range and refuted over `[70000, 80000]` (disjoint): satisfied, old
     and new;
   - W7: proven over the asked range and a second claim, proven, over the asked range written
     with a duplicate constraint: refused on `main` with `illFormedRange`; satisfied by the old
     form (intended, #799);
   - W8: the pair of W1 with the claims in the other order: the same verdict and the same set
     of reasons.
   Falsified by any other verdict.

P0.7 (missing entries of the evidence list). With the pair of W1 and an inventory stating 2
   records for the key: refused. The same with the tested record deleted from the claims at hand
   and the inventory still stating 2: refused, "2 stated, 1 at hand". Without an inventory, the
   deletion turns the refusal into satisfied (the model cannot see an omission it is not told
   about). S7a to S7c keep their outcomes.
   Falsified if a deletion is accepted while the inventory states the deleted record.

P0.8 (refutations that apply). S6a refused, S6b `direct`, L4 refused, W5 refused, W6
   satisfied, as above. A refutation over a range that overlaps the asked range applies even when
   a proven claim over a wider range serves.
   Falsified by code printed while a refutation whose range is not provably disjoint applies.

P0.9 (candidate and generated code). The printed code of every scenario with code is the
   generator's print of the chosen candidate's own lowering (`run_code`,
   `run_planned_candidate`, re-proved), and, for F on `main`, the code is that of `direct`.
   Falsified by a theorem that cannot be proved again, or a pinned code text that differs from
   the print of the chosen candidate.

P0.10 (ties and order). C5 (reversed candidate lists give the same text and code) and C6 (a tie
   without a tie rule is a refusal) unchanged; `run_perm` re-proved. The verdict of the model does
   not depend on the order of the claims (W8, and F with its two claims reversed).
   Falsified by a different outcome under a permutation.

P0.11 (generated code and an independent reference). Every printed function agrees with the
   oracle: S1-A exactly on every `x < 2^20` and eight boundary values; the exact scenarios exactly
   on every `x < 65536`; the scenarios within 2 within 2 on every `x < 65536`, F among them.
   Falsified by any disagreement.

P0.12 (open realization and quality changes). Nothing here depends on the open pull requests
   for realization plans and quality selection; their code is the copy of `d2e097d`. Predicted:
   none of the differences above comes from that copy.

## Negative controls

- NC1: the S1-A function with its first `7u32` changed to `8u32` is rejected by the oracle.
- NC2: with rule C, a record that does not meet the level over the witness's own range still
  defeats it (W1): if W1 were satisfied, rule C would not be what the model implements.
- NC3: the old-form reference is checked against the old snapshot: on every scenario of
  `d2e097d` (except F, which is where the forms differ) the reference copy and the model of
  `main` agree on whether the candidate's requirement is satisfied, and on F the reference
  refuses `direct` as the old record says. If the reference disagreed with the old pinned
  verdicts, its old column would not be evidence of the old model.
- NC4: a mutated pin. `check.sh` changes one character of a pinned expectation in a copy of the
  scenarios and requires that the copy fails to elaborate.

## Proved, evaluated, measured, assumed

"Proved": by the kernel for every request and every list of candidates, with the three
standard axioms. "Evaluated": on the listed inputs by `#guard` or `#guard_msgs` (not kernel
checked; `run` sorts with `List.mergeSort`). "Measured": the printed Rust compiled and run
against the oracle on the stated inputs. A finite run is not a guarantee for other inputs.

## Amendments

None yet.
