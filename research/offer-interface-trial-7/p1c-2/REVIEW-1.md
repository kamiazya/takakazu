# Independent review 1 of PLAN.md (743c4be): accept with fixes, nothing measured yet

Verdict: accept with fixes; re-review required before measuring. Conditions (1), (2), (6) and (7)
are met; (3), (4) and (5) are not yet, and run 1 could be underestimated. Findings, most serious
first (lines of PLAN.md at 743c4be):

1. (:76-77) The 19 grid runs reuse the dummy printer's rate from P1c (3.417 s, reading only
   `Init`). The real printer starts `lake env lean --run`, imports F's `GenerateExamples` and
   evaluates F's functions over the grid in the interpreter; the output mutants may also need
   `T7Grid` rebuilt against each mutated library. Neither the fixed cost nor the evaluation is in
   any term. Fix: a grid run = fixed cost + elaboration of `T7Grid` and the printer + a
   measurement of evaluating main's functions in the same shape (a new M6), and the rebuild count
   in the formula.
2. (:66-68, :78) M5 does not represent the meta checks: `T7Meta` imports F's closure at run time
   (`importModules [OfferTrial.T7]`), while M5 is measured on fixtures importing `Assurance` only;
   the closure scan and the number of rows have no cap. Fix: K × (M5 + F1), and a cap on the rows
   the closure check scans.
3. (:86-87) The proof-form rule does not fit the P3 draft, which uses `rfl` (kernel evaluation of
   F's functions), `cases`, `obtain`, `dsimp only` and `simp only` with local hypotheses. As
   written the trial would be unregistrable, and reading it loosely after measuring would be a
   free choice. Fix now: say which list "listed lemmas" means, whether `rfl` and others count,
   commit the counting script, and cost any command whose cost was not calibrated at the
   `maxHeartbeats` bound times the slowest measured time per heartbeat.
4. (:44-68) The method is not fully fixed: how M3's 60 definitions are chosen (no committed
   generator), M4's 20 `simp only` problems (P1c has only 5), what "cold" means (page cache), and
   how declarations are counted.
5. (:50-64) Measured with `lake env lean` per file, while `run.sh` uses `lake build` of a new
   package (manifest, traces, `lean -o -i -c` per module). Fix: measure M3 and M4 through a package
   made by the trial's `package.py` and built with `lake build`.
6. (:77) Repeated elaboration is not stated: `T7` imports `T7Wrappers`, so run 1 elaborates the
   wrappers again; `T7Wrappers` must count in T. (`run.sh` also lacks a build step for `T7Spec`, a
   draft error.)
7. (:90-93) Leaving the A6 printer out as a "risk" takes a step out of the estimate, which loosens
   section 9. Cover it by finding 3's rule.
8. Steps missing from the formula: in Phase M, the copy of F per mutant (`.lake` about 141 MB × 15)
   and the ES runs; in run 1, the integrity rows I1 to I8 (I2 may use the network), `shards.py` and
   `twins.py`.

No problem with (c): only file sizes of F's oleans are read (M2); no term depends on a trial
outcome. The ratio r is likely 1.

Next: the plan is revised against the finished P3 files and `run.sh`, reviewed again, and only
then measured. This is still the one change of method the maintainer approved; the revision fixes
the plan before any measurement and is not a second change.
