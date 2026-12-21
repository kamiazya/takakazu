# Trial 5: own requirements at the head of #828, and unit 5 at later heads

A supplementary trial of the feature recorded in `docs/incubation/realization-offer.md`. Its
preregistration is [PREREGISTRATION.md](PREREGISTRATION.md), committed together with exactly the
files of `expected/` and this README at `d495026`, before any trial code. Its Amendment 1 is
committed before any trial code and before any run.

Trial 4 (`../realization-offer-trial/`) stays as recorded: the change to
`realization-selection/select` refuted as registered at `140d63b`, P1 incomplete. This trial
does not re-judge it. It asks again, at the blobs to be placed (`eb2b02f`, the head of #828),
what trial 4 left refuted or incomplete, with controls that can be caught, and it checks that
the later heads of #844, #847 and #851 change unit 5 only in proofs or by renaming.

M7 and M8 (here L7 and L8) are judged by trial 4's strict reading, applied more strictly than
trial 4 applied it: a theorem that stays true under a mutation never catches it, even if a
prediction names it, and each prediction a mutation serves must be caught on its own. Under
this rule they are expected "not built, not caught" again, so the change is expected to stay
refuted as registered; the preregistration states this before the run (and Amendment 1 restates
it). Rule F is a post hoc analysis that adds information only; Amendment 1 takes one of its
theorems, the negation for L6 and P3 (N6-P3), out of it as registered evidence.

Nothing in this directory is a result yet. No trial code exists.

## Layout

| Path | What it is |
| --- | --- |
| `PREREGISTRATION.md` | objects, predictions, controls, verdict rules, reuse, reproduction |
| `expected/stmtdiff_selftest.diff` | the two lines tool E's self-test must find (written with `Eq`, as the tool prints) |
| `expected/P1.txt` | the declarations P1 lists as changed |
| `expected/P1-generated.txt` | the names Lean v4.36.0 generates for a structure, with the source lines |
| `expected/hunks-*.diff` | `git diff` texts between the commits compared (C1 to E, C2 to #844, C6a to #847, E to #851) |

Tool E is used by path from `../realization-offer-trial/oracle/stmtdiff/`, unchanged and
checked by hash.

## Running

Not yet possible: `check.sh` and `run.sh` are written after the preregistration commit. The
plan is under "Reproduction and resources" in the preregistration: one Lean build at a time,
`LEAN_NUM_THREADS=1`, the build cache of trial 4 moved through the worktrees.

## Draft pull request

#855, branch `claude/realization-offer-trial-2`.
