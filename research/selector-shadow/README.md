# Shadow study: dependency-graph selection of CI jobs (report-only)

Research record for issue #660 ("Evaluate conservative dependency-graph CI selection against full
validation"). Nothing here changes CI, `scripts/experiments-matrix.py`, the workflows or any
required check. The selector only prints what it would select.

## 1. Pre-registration (written before the replay and the controls were run)

### Question

On pull requests, `scripts/experiments-matrix.py` selects every experiment whenever a change
touches `Evidentc/`, `std/`, `scripts/`, `.github/`, the root Lake files, or anything outside its
classified areas, and the seven suite jobs of `experiments.yml` (library, governance, ir-fuzz,
graph-generators, reference-realization, conformance-harness, generation) run on every event.
Can a selector built from the actual dependencies (Lean imports, Lake requires, the files each
check reads) select fewer jobs without missing a job whose result the change can alter?

### Hypothesis H

`select.py` (a) has **zero false negatives** on the replay set and on the injected changes, and
(b) saves a **meaningful share** of runner job-time on pull requests relative to both the full
run and `experiments-matrix.py`.

### Two semantics, both measured

- **strict** — a job counts as affected if any step of it can change result. Every `check.sh`
  except contract-vacuity's runs `lake build` at the repository root (and in `std/`), which
  builds every module of evidentc and evident; so in strict mode every such job reads every
  shared module.
- **precise** — the same, except that the whole-library build step inside each job is taken to
  be covered by the `library` job (assumption **A1**: the library job runs the same `lake build`
  on the same tree, under a tighter memory bound, and is always selected for a shared-module
  change; so a failure of that step in any job is also a failure of `library`). A job is then
  affected by a shared module only if its own Lean files import it transitively.

### Criteria and refutation conditions

1. **False negatives (primary).** For every replayed PR run: a job that failed in CI and whose
   selector id is not selected is a false negative. For a failed `check (a, b, …)` group, the
   failing member is read from the job log; if the log is unavailable every unselected member
   counts. For every injected change: a job that the independent oracle (§3) says a full run
   would exercise, and that is not selected, is a false negative. **H(a) is refuted by any
   false negative**, in either source. "None observed" is reported as *tested*, not *proven*.
2. **Savings (secondary).** Estimated runner job-seconds of the jobs a run would execute, for:
   full run, `experiments-matrix.py` (as recorded in CI), select.py strict and precise.
   **H(b) is refuted if the median saving of precise mode relative to experiments-matrix.py over
   completed PR runs is below 10%, and the total saving over all replayed runs is below 10%.**
   (10% of the ~83 job-minutes median per PR run in the #658 baseline is about 8 minutes.)
3. **Over-selection** relative to the oracle on the controls, and the selector's own run time.
4. **Liveness of the controls.** A deliberately broken selector (import edges from shared
   modules dropped; unclassified paths selecting nothing; no merge-base graph) must produce at
   least one false negative on the controls; otherwise the controls are not live.

### Known limits fixed in advance

- CI failures in the window are few (the #658 baseline counted 18 failed PR runs, 16 of them
  on one Lean-upgrade PR), so the replay can refute H(a) but has little power to support it;
  the injected changes carry most of the weight.
- The scope is `experiments.yml` (the required check). `acceptance.yml`, `gpu-conformance.yml`,
  `commit-messages.yml` and `lean-upstream.yml` keep their own path filters and are not
  modelled.
- No Lean or cargo build is run. Whether an injected change actually fails a job is not
  observed; the oracle states which jobs *read* the change.
