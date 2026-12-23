# Result of the one approved re-estimate: not registrable (run 1)

Status: **trial 7 is closed as "could not be registered"** by the maintainer (2026-12-23). It is distinct from a refutation, a confirmation and an Incomplete formal run: nothing was registered or run. Nothing outcome-related was run. No measurement under PLAN.md v2 was made, because its fixed terms already decide run 1 (REVIEW-2, finding 1).

## Arithmetic (fixed before any measurement)

The constants come from P1c (p1c/CALIBRATION.md and analysis.md), fixed before v2 was written:

- BM-cold = 865.0 s (main's cold build, which run 1 performs);
- c_unc = 26.77 s per uncalibrated item (rule P of PLAN.md v2, from REVIEW-1 finding 3);
- the counts below, from `tools/count.py` on p3/ (reproduced by REVIEW-2).

Run 1 contains 56 uncalibrated proofs plus ExtraAxiom's control (57 items), and 48 `#print axioms` lines.

- With the axiom prints costed as v2 wrote: (865.0 + 105 × 26.77) × 1.5 = 91.9 min > 60.
- Without them, as REVIEW-2 (b) says they should be: (865.0 + 57 × 26.77) × 1.5 = 59.8 min.

Every remaining term of run 1 is positive. They include 75 `L_fix`, 33 axiom mains each paying L_env + I_E, 20 grid runs, 7 T7Meta runs, I1–I8 and the self-tests. Under P1c the fixed part of run 1 alone was 348.6 s. So R1 × 1.5 > 60 min under any measurement that v2 allows.

Phase M was estimated by reading at about 10 min × 1.5, which fits; that does not matter, because both stages must fit.

## What decides it

- **Rule P.** Each proof form that P1c did not calibrate is costed at the heartbeat bound times the slowest ms/heartbeat measured. It was chosen in REVIEW-1 so that A6 and unmeasured forms are not underestimated. It is a pessimistic rule, not a measured cost, and it is not an upper bound either (REVIEW-2 (b)). Changing it now, knowing its effect, would be a second change of method.
- **The cold build of main inside run 1** (865 s, 21.6 min × 1.5).

## Under the author's conditions

The author approved exactly one change of the estimation method. If it also failed, the instruction was to record that the trial could not be registered and to return the decision to the author, without changing the method again. This record does that. Not changed:

- the 1.5 factor;
- the 4× factor;
- the 60-minute cap;
- the mutants;
- the verdict and refutation conditions.

## Found on the way (for any later registration)

- A latent defect in the fixed P3: `package` (p3/run.sh:320-324) stops if the package directory exists. Run 1 on an F or main checkout already used by Phase M or the self-test would stop after B1 and become Incomplete. Any procedure must use fresh checkouts.
- The TODO-P1c option values in 97 p3 files must be replaced before registration. That changes p3/SHA256, so the allowed substitution must be fixed in advance (REVIEW-2 (a)).
