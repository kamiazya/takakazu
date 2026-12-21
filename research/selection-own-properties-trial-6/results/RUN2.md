# Run 2 (supplementary, descriptive)

- Trial commit: `ad89026`, started with `git status --porcelain` empty, 13:49Z to 13:52Z (the log starts at 13:49:39Z) on
  2026-12-21. Log: [`ad89026.log`](ad89026.log), SHA-256
  `5f77dc07a96750c2f34a32a0c525f1e7b09bdc8497f0e9406b77befc8e4358cb`, unchanged.
- Summary line: `PASS: 168  FAIL: 0  INCOMPLETE: 0`.
- **This run is supplementary.** A later run is supplementary, and a post hoc fix changes no
  verdict (PREREGISTRATION.md, "Resources"). The verdict of trial 6 is run 1's
  ([`RUN1.md`](RUN1.md)): refuted. Nothing below re-reads it.

## The change from run 1's commit

`ad89026` changes four lines of trial code and nothing else (`git diff e8f3f22 ad89026`):

- `set_option maxRecDepth 8192 in` before `P50_T3m_P3a`, `P50_T8_P8c` and `NK1_T4a` in
  `OfferTrial/T6.lean`, the three declarations that stopped at the recursion limit in run 1.
  The option bounds the elaborator's recursion only; the statements, the proofs (`decide`) and
  the axioms are as before.
- The indentation of one structure field in `SCneg_h` (`OfferTrial/T6Scratch.lean`, a negative
  control of SC), which did not parse. With whitespace ignored, the diff of that file is empty.
  This error was not reached in run 1, because the module imports `OfferTrial.T6`.

No statement, mutant, wrapper, instance, specification (`T6Spec`'s blob is unchanged), tool,
counting rule or expected file changed.

## What the run observed

| part | observed |
|---|---|
| critical pairs (L6, P3), (L6, P4), (L6, P8), (L7, P4), (L8, P3(c)), (L8, P8) | 6 of 6 CAUGHT |
| held-out K1 (P4); K2 (P3(c), P8, P4) | 4 of 4 CAUGHT (descriptive) |
| held-out K3 (P3, P4, P8) | 3 of 3 NOT CAUGHT: no negation theorem is registered for K3 (see below) |
| soundness Spec_T3x, T3m, T4a, T4b, T8 | elaborate, on the three standard axioms; SC reports nothing |
| SC negative controls (direct, transitive) | both flagged |
| IS of the five; IS negative controls | five agree; three controls rejected |
| COR at E′; NCOR-L6, L7, L8, K1, K2, K3 | COR holds; 6 of 6 NCOR elaborate (class C, counted apart) |
| negative control of selectivity; B2 | passes; passes |
| P50 | the 19 instances elaborate |

Read with care:

- **Post hoc, descriptive only.** Run 2 ran trial code with two fixes made after run 1, so its
  code is not run 1's. In run 2, every registered row passed. This is not the trial's verdict,
  and it is not an assurance of E′ or of the product.
- A caught pair means the statement of the theorem, with `Candidate.facts` replaced by the
  wrapper copy `factsVia profileMk` of the mutated definition, is shown false by a proved
  counterexample, and not only that its proof breaks. The wrapper copy is tied to the mutant by
  the text identity check of the wrappers (a PASS row of `integrity`). Run 1 could not show this.
- COR and soundness rest on the specification's nominal independence: they guard against the
  docstring and the body drifting apart, not against an error they share.
- K3 (`own` duplicated): no negation theorem is registered, so its pairs are not caught. Under
  K3 the five theorems are in the library's error set (their proofs break). Whether their
  statements stay true under K3 was computed by hand only, and was not checked. `NCOR_K3`
  elaborates, so K3 differs from the specification; that is class C and is counted apart.
