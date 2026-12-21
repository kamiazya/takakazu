# Trial 5: own requirements at the head of #828, and unit 5 at later heads

A supplementary trial of the feature recorded in `docs/incubation/realization-offer.md`. Its
preregistration is [PREREGISTRATION.md](PREREGISTRATION.md), committed together with exactly the
files of `expected/` and this README at `d495026`, before any trial code. Its Amendments 1 and 2
are committed before any trial code and before any run (`a6f7c26`, `5dfdbac`).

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

The trial code was written after Amendment 2 and run on 2026-12-21. The results, the verdicts
and the deviations are in [results/RESULTS.md](results/RESULTS.md). The registered run is run 1,
`results/5dfdbac+worktree.run1.log`. Runs 2 (`results/5dfdbac+worktree.log`) and 3
(`results/56b28f9.log`, from the commit) are supplementary, after a post hoc harness fix (D3).

The results in short:

- S (trial 5) is **refuted as registered**, as stated in advance. L6 is caught for P3. L6 for P4
  and P8, L7 for P4, and L8 for P3(c) are not built, not caught.
- The unit 5 mapping and U3 are **Incomplete** in the registered run: their git-diff text checks
  were not decided (D3).
- Supplementary, after D3: they hold in runs 2 and 3.

## Layout

| Path | What it is |
| --- | --- |
| `PREREGISTRATION.md` | objects, predictions, controls, verdict rules, reuse, reproduction |
| `expected/stmtdiff_selftest.diff` | the two lines tool E's self-test must find (written with `Eq`, as the tool prints) |
| `expected/P1.txt` | the declarations P1 lists as changed |
| `expected/P1-generated.txt` | the names Lean v4.36.0 generates for a structure, with the source lines |
| `expected/hunks-*.diff` | `git diff` texts between the commits compared (C1 to E, C2 to #844, C6a to #847, E to #851) |
| `OfferTrial/T5Cands.lean` | `xr` (P41(i)) and trial 2's `cD`, `cS`, `cF` without `Offer` (P41(ii)); builds at main and E |
| `OfferTrial/T5Repr0.lean`, `T5Repr.lean` | P41(i): the guard at main, the guard at E |
| `OfferTrial/T5S.lean` | at E: P8's single cases, P40, B1, B2, `factsVia`, `profileM6` to `profileM8`, the registered expected values evaluated by the W controls, D0 to D8-P8, N6-P3, the F2 theorems |
| `OfferTrial/T5U3.lean` | U3(c): the values of `Metrics.maxError` and `Metrics.divisions` by `rfl` (E and M51) |
| `mains/T5W.lean`, `mains/T5Print.lean` | the W controls; the printed forms of P41 (run with `lake env lean --run`) |
| `tools/package.py` | assembles the trial package for main, E or M51 (trial 4's `modules.py` first, then the modules) |
| `tools/classify.py` | P1's classifier and its self-test; P1b(b); the auxiliary rule of U1 to U3; U4's list |
| `tools/identity.py` | the identity check of `profileM6`, `profileM7`, `profileM8` |
| `tools/judge.py` | the W controls, the counting rule for L6 to L8 (Amendments 1 and 2), rule F's table |
| `check.sh`, `run.sh` | one step at a time; every step in the registered order, logged to `results/` |
| `results/` | the logs of the runs and `RESULTS.md` |

Reused from trial 4 by path, unchanged (checked against `d495026` by `check.sh integrity`): tool E
(`../realization-offer-trial/oracle/stmtdiff/`), the package templates, `OfferTrial/Base.lean`,
`Twins.lean`, `Fixture.lean`, `S.lean` (P2(a), P2(b), P3 to P9), `mains/Twins.lean`, and the tools
`modules.py`, `twins.py`, `errset.py`, `shards.py`, `imports.py`, `mutate.py`.

## Running

```bash
export RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1
export TRIAL_CACHE_HOME=<dir with .lake and std/.lake>   # the build cache, moved into each worktree
export TRIAL_TMPDIR=<dir for temporary copies>           # optional (deviation D1)
./check.sh integrity      # hashes, pinned commits, blobs, R1, the expected text checks
./run.sh                  # every step in order; the log goes to results/
```

`check.sh` uses worktrees under `.work/` and writes outputs under `out/` (both ignored). One Lean
build at a time; no Mathlib.

## Draft pull request

#855, branch `claude/realization-offer-trial-2`.
