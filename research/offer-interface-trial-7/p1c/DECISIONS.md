# P1c: readings fixed before calibration starts

The problem list (`PROBLEMS.md`, section 9) found nine places where the preregistration is not
explicit about calibration. Each is read on the strict side and fixed here, before any calibration
step runs. None changes a verdict rule, a target, a prediction or a falsifier.

1. **Tool E's self-test builds a temporary change of `main`.** It is one of "the self-tests of
   section 7.1", which section 7.2 allows in P1c; it is a scratch build of `main`, never of F, and
   reads no declaration of section 2. Allowed, recorded with the other self-tests.
2. **IS and SC need fixtures that are not rows here.** Trial 6's controls name E′ and are not
   reused. New fixtures are written over `main` only, committed with P3, and the self-tests of IS
   and SC run on them after P3 and before P4. A failing self-test stops registration (section 7.1).
3. **`mutate.py`'s self-test needs the P3 replacement texts.** It is text only: apply each
   replacement to a copy of F's files and check that it applies once and leaves every other line
   byte-equal. It builds and elaborates nothing, so it is not a mutant build and does not begin the
   trial (section 0). It runs after P3 and before P4.
4. **"Fixtures of `main`".** Any declaration of `main` (library functions included) that is not a
   declaration listed in sections 2 and 5 may be used, as the list does.
5. **P3 values larger than the calibrated sizes.** If any size fixed in P3 (grid cells, list
   lengths, literal inputs of A6, A7, O7, O8′) exceeds the largest size of the same kind in
   `PROBLEMS.md`, the resource bounds do not cover it: the trial is not registered, and the gap is
   returned to the maintainer. No problem is added to the list after P1c starts.
6. **Rounding.** Each bound is 4 times the largest measured need, rounded up: `maxRecDepth` to the
   next integer, `maxHeartbeats` to the next multiple of 1000 (its unit), wall time to the next
   whole minute. The bound is not raised to Lean's default or to the placeholder of section 3. On
   the B-own rows, a need above the bound refutes, as section 7.2 states.
7. **Per-step wall limits and the 60-minute abort.** Both apply. A step that exceeds its own
   limit is a resource shortage (Incomplete); Phase M and run 1 still each abort at 60 minutes in
   all (section 9). Registration still requires the estimate times 1.5 to be at most 60 minutes
   for each of Phase M and run 1.
8. **Partial rebuilds of F unmutated** count as builds of F unmutated (section 7.2); they read and
   change no source.
9. **Tool E's fixed pattern list names `sortByName`, which F does not have** (it exists at
   `main`). This is not a calibration matter; it is recorded here so that P3 fixes tool E's list
   for F, with the reason, before registration, and the independent review of P3 checks it.
