# P1: the candidate frozen

- F = `49b2f4250ec34c67722acd4ef473ab8b8286e6da`, tree `a335c2fc43b1f85700e091a189f64903436196bf`,
  the head of the stack's last draft at the time of freezing. This branch starts at F; F is its
  first parent and an ancestor of every later commit of the trial.
- `blobs.txt` lists every file that `git diff --name-only fee578ce F` names (28) and the 8 rows of
  trial 6's R1 list that F does not change (7 files and `lean-toolchain`), each with its blob at F.
  It equals the blob table of section 3 row for row (36 rows; checked by a script that reads both
  and compares paths and blobs; no difference).
- Correction before registration: section 3 said "9 files" for the unchanged R1 rows. Trial 6's
  R1 list has 11 files (`PREREGISTRATION.md`:132-136 at `8c213a9`); F changes 4 of them
  (`Plan.lean`, `Examples.lean`, `Negative.lean`, `std/Evident/Computation/Realization.lean`), so 7
  are unchanged, plus `lean-toolchain`. The table always had these 8 rows; only the count in the
  sentence was wrong, and it is corrected.
- From here on, the candidate under test is F and nothing else (section 3, freeze rule).
