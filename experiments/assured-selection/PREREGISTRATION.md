# Preregistration: requirement-driven selection on the integrated assurance model

Written before any code of this experiment. Later edits are appended under "Amendments" with a
reason; the text above them is not rewritten. Where an amendment fixes the details of a scenario,
it is committed on its own, before the commit that first evaluates that scenario.

## Starting points

Fixed commits, checked when this was written:

- realizations and plans: `1530ab4`;
- quality requirements and selection: `dae1500`;
- the path from a request to code (`run`): `7de6e60`;
- the assurance model with allowed assumptions, subjects and input ranges integrated: `1cf179a`.

This branch is the merge of the third and the fourth. The assurance model is used as it is at
`1cf179a`. This experiment does not edit `std/Evident/Verification/Assurance.lean` or
`Evidentc/Claim.lean`, and defines no rule of its own that decides whether a claim supports a
requirement, whether a range covers another, whether an assumption is allowed, or whether a
refutation applies. Everything that connects the two sides is an adapter in its own module: it
converts data and calls the model. Where the model cannot express something the path needs, the
result is recorded as a gap; the adapter does not fill it.

## Question

When the path of the previous experiment asks the integrated assurance model, instead of the
earlier id-only check, which of the wrong states that the previous experiment left open are
excluded, and by what: a type, a theorem, or only a convention?

## Decisions taken as given

D1. A tie is refused by default, with the tied candidates and the reason; a request may state a
    tie rule.
D2. Candidates are normalized by name order; duplicate names are refused; independence from the
    order of enumeration remains something to prove.
D3. The pair of calling convention and reading is managed by the compiler. A request selects one
    of the supported pairs; it does not write one.
D4. Where the completeness of the evidence can be checked, the complete check is used. On a path
    that needs an inventory, a missing inventory is a refusal; the path never falls back to the
    plain check silently.
D5. A fact that rests on a measurement refers to a measurement record.

## Hypotheses

Each is falsified by the observation named after it. "Proved" below means for every request and
every list of candidates, by the kernel, with the standard axioms only.

G1 (subject). A claim with the id that a candidate needs but about another subject does not make
   that candidate admissible. The subject of a candidate's claim is derived from the candidate
   (its realization and its site), not written by the candidate as free text.
   Falsified by an admitted candidate whose only evidence is about another subject.
   Sub-question recorded either way: what can serve as the subject of a realization, and whether
   the impostor of the previous experiment (another implementation naming the claim id of an
   absent candidate) is now refused.

G2 (range). Evidence over a range that does not cover the inputs of the need does not make a
   candidate admissible. Two ranges that only together cover do not either.
   Falsified by an admitted candidate whose evidence covers less than the need.
   Recorded: how the need's predicate on inputs is related to the range the assurance model
   compares, and whether that relation is proved or stated.

G3 (assumptions not allowed). A candidate whose evidence carries an assumption that the request
   does not allow is not selected.
G4 (allowing does not raise the level). Allowing an assumption never turns evidence of a lower
   level into evidence of the level required.
G5 (refutation). A candidate with an applicable refutation of its claim is not selected, whatever
   else supports it.
G6 (missing inventory). On the path that requires an inventory, a missing or incomplete inventory
   yields a refusal with that reason; no code is printed; the plain check is not used instead.
G7 (chosen is printed). As before: the code is the printer's output for the chosen candidate's
   own lowering, and the plan's realization is that candidate's. The theorem of the previous
   experiment is re-proved for the adapted path.
G8 (no candidate). When no candidate is admissible, the outcome is a refusal with at least one
   reason per candidate, and the reasons from the assurance model are the model's own refusal
   reasons, carried through unchanged.

For G1 to G6 the aim is a theorem about the adapted `run` that reduces to a theorem of the
assurance model. Where only an evaluation on scenarios is obtained, it is reported as that.

P1 (readings). With D3, a request whose reading computes (the counterexample of the previous
   review: the identity function printed as exact) cannot be written.
   Falsified by constructing such a request against the adapted types.

P2 (capabilities derived). The capabilities a candidate needs (integer division, shift, word
   width, branching, and the target features the existing IR distinguishes) are computed from its
   lowering; a candidate cannot state fewer. Limited to what the existing IR covers.
   Falsified by a candidate admitted in an environment that lacks an operation its lowering uses.

P3 (costs separated). Costs that are computed from the lowering (operation count, division
   count, branch count) are a different type from costs that need a run (time, memory). A static
   count cannot be passed where a measured cost is required, and a measured cost cannot be
   constructed without a reference to a measurement record (D5). A cost whose method, unit,
   environment or comparability is unknown is never preferred: an objective over it gives
   "undetermined".
   Falsified by a selection decided by a cost of unknown provenance, or by a static count
   printed as measured.
   Stated limit, fixed now: a reference to a record does not show that the record exists or says
   what the fact says. Whether anything more can be had is recorded, not assumed.

P4 (no change after selection). The calling convention of the printed function is determined by
   the selected pair of D3 and the chosen candidate; no argument of the printing step can change
   it.

## Scenarios

On `scale x = 7 * x / 10` with the realizations `direct`, `split` and `fixed` of the earlier
experiments. No new realization unless a scenario cannot be built without one (then by an
amendment). The Rust printer only.

S1. Baseline: the scenarios A, B and E of the previous experiment give the same outcomes on the
    adapted path, with evidence about the right subjects and ranges.
S2. Same claim id, another subject → excluded (G1).
S3. Evidence over a smaller range than the need → excluded (G2).
S4. Evidence under an assumption; the request allows none → excluded; the request allows that
    name → admitted at the level the evidence has (G3).
S5. Evidence "tested", required "proven", every assumption allowed → excluded (G4).
S6. A proven claim and an applicable refutation → excluded (G5).
S7. Inventory required and missing; inventory present but a claim deleted → refused (G6).
S8. Every candidate excluded, each for a different assurance reason → refusal listing them (G8).

Expected outcomes in detail are fixed by Amendment 1 before evaluation.

## Negative controls

Each scenario has the matching positive case (the same input with the defect removed is
admitted), so that an exclusion is not explained by the path refusing everything. In addition:

C1. The impostor of the previous experiment.
C2. The request with a computing reading (P1).
C3. A candidate that states no capability while its lowering divides (P2).
C4. A cost marked measured with no record; a static count offered as time (P3).
C5. Permuted candidate lists give the same outcome (D2).
C6. A tie without a rule prints no code (D1).
C7. The printed function with one constant changed fails the run against the oracle.

## Comparison to record

The range-aware check exists in the snapshot in one form (here called form A). Another form
(form C) has been proposed in the maintainer's notes. The difference between them that matters
to this path is recorded: for which of S1 to S8 they could give different outcomes. This
experiment evaluates form A only and changes neither.

## Proved, evaluated, measured, assumed

As in the previous experiment. In addition, every hypothesis is reported with what excludes the
wrong state: a type (the state cannot be written), a theorem (it can be written and is refused,
proved for all inputs), an evaluation (refused on the scenarios run), or a convention (nothing
refuses it).

## Reproduction

`experiments/assured-selection/check.sh` builds the modules, prints code and records, compiles
and runs the Rust against an oracle that does not read the Lean development. The README lists
commands and versions.

## Amendments

(none yet)
