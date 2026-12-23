# Independent review of P3

Reviewer: an independent reviewer that wrote none of these files. Read-only; nothing was elaborated in Lean.

Verdict after round 9 (11dcd06): **accept.** P3 can be fixed, apart from the items below that are left to the maintainer and the P1c-2 resource values.

## Rounds

Independent review of P3, eight rounds (a21317e, c07d1a0, 57a2d64, 92b844b, c215998, f1c80d4, ce52182, 12231f8). Read-only; nothing was elaborated in Lean. Checks were run with `python3 -I`, and run.sh's functions were extracted into a scratch shell. Verified:

- the mutant table, mutate.py and identity.py against F byte for byte (all PASS, including the per-row Wrappers/);
- compare.py, errset.py and shards.py as byte copies of their sources;
- the 36 integrity rows;
- B1-EXPECTED.tsv, reproduced by `b1.py expected` (598 rows). Its rule G4 was checked by hand on Plan.lean:647-648 and tested for omissions with a body-inclusive variant (none found). `b1.py selftest`: 6 PASS;
- the grid count (35,156, within PROBLEMS.md's largest dummy grid);
- P3/H4 as a fair cell: F's coverCheck never returns notCovered, so the cell tests F's real behaviour, and the failure is predicted in advance;
- `sha256sum -c` on fresh checkouts;
- classify_selftest (16 PASS), plus added edge cases.

Fixed over the rounds:

- missing B4 mechanisms and B6 cells;
- `decide` used with free variables;
- import cascades, now split per row, with a shared-module table read in 6.1a order;
- axioms.py skipping wrapped reports;
- B1 refuted by construction through `variable` lines (rule G4);
- missing self-tests;
- 19 git-ignored files that SHA256 listed;
- the classification of failures, changed in steps to follow 6.1a's table order:
  - "(kernel) interrupted" and excessive memory are other;
  - only 137 and 143 count as killed, and Lake's child codes are read;
  - kill is the last fallback;
  - a wall-limit 137 always stops the run.

Round 9 (11dcd06) added a budget check after the last step of Phase M and of run 1, closing the last path past the 60-minute limit; with `sha256sum -c` passing on a fresh checkout, P3 can now be fixed, apart from the three maintainer items and the P1c-2 resource values.

## Remaining minor point (accepted)

Steps that do not go through `step` (errset and similar) can run slightly past the budget until the next `budget` or `step` check stops the run. They only read logs, and the end record is stopped by the following check.

## Left to the maintainer, under section 0

1. Rows without a Spec (AL, VE, LS, DK, CV, A9, A10, and the B-own rows SF and GOS). Under condition 5 and B5 they read as not caught, and B5 as refuted.
2. O8′ paired with `Offer.generate_own_support`: no negation can be stated.
3. "Not built, not caught" for output mutants whose output cannot be produced (OUTPUT-MUTANTS.md).

Also open: the P1c-2 resource values (the re-estimate).
