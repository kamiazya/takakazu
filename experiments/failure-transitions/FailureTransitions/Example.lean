import FailureTransitions.Mutants

/-!
# A decided example (H13)

A concrete sequence, decided by the kernel, with the parameters of the trace (`defaultParams`:
8 cells, `s = 8`; `R = 2`, `K = 3`). A job of 2 steps in mode `pfx` with `fault 1` commits 1 step;
the same in mode `all` fails with `step_failed`; `retry 2` completes as `ok` and `retry 3` fails
with `retry_exhausted`; an initial cell `2^24` gives the declared failure `range` at cell 0;
after `lose`, `queryState` and `queryValue` fail with `device_lost`; after `reinit`, version 0
holds the initial cells, and the pattern query misses (a cache without stamps would hit the entry
of before the loss, whose value is the same); a stale entry under the policy `fail` gives
`stale_cache`, and under `recompute` the new value.
-/

namespace FailureTransitions

/-- An initial cell at `2^24`, the bound of `s = 8`. -/
def cellsHigh : Cells := [BitVec.ofNat 32 (2 ^ 24), 0, 0, 0, 0, 0, 0, 0]

/-- The parameters `g0, g1, mask, scale, amp` and one pixel, as in derived-reuse. -/
def patternValues : List Nat := [0x80000000, 0, 15, 1, 20, 0x10101010]

def example1 : List Op := [
  .initHeat cellsM .ok, .submitStep 0 2 .pfx .ok, .completeStep 0 0 (.fault 1), .commit 0 0,
  .queryState 0 1, .submitStep 0 2 .all .ok, .completeStep 0 1 (.fault 1), .commit 0 1,
  .discardStep 0 1, .submitStep 0 1 .all .ok, .completeStep 0 2 (.retry 2), .commit 0 2,
  .submitStep 0 1 .all .ok, .completeStep 0 3 (.retry 3), .discardStep 0 3,
  .initHeat cellsHigh .ok, .submitStep 1 1 .all .ok, .completeStep 1 4 .ok,
  .initPattern 1 1 patternValues .ok, .queryValue 0 0 0 .exact .recompute .ok, .lose,
  .queryState 0 2, .queryValue 0 0 0 .exact .recompute .ok, .reinitHeat 0 .ok, .queryState 0 0,
  .reinitPattern 0 .ok, .queryValue 0 0 0 .exact .recompute .ok, .write 0 0 0 0x20202020,
  .queryValue 0 0 0 .exact .fail .ok, .queryValue 0 0 0 .exact .recompute .ok]

theorem example_decided :
    results cfgM Comp.empty example1 = [
      .ok (.heat (.created 0)), .ok (.submitted 0), .ok (.failed 0 1 .deviceFault), .ok (.committed 1),
      .ok (.heat (.state 1 [0, 0, 0x400, 0x800, 0x400, 0, 0, 0])), .ok (.submitted 1),
      .ok (.failed 1 1 .deviceFault), .error (.heat .stepFailed), .ok (.discarded 1), .ok (.submitted 2),
      .ok (.completed 2), .ok (.committed 2), .ok (.submitted 3), .ok (.failed 3 0 .retryExhausted),
      .ok (.discarded 3), .ok (.heat (.created 1)), .ok (.submitted 4),
      .ok (.failed 4 0 (.declared "range" 0 .realization)), .ok (.pattern (.created 0)),
      .ok (.pattern (.value 0x24242424 false)), .ok .lost, .error .deviceLost, .error .deviceLost,
      .ok .reinitialized, .ok (.heat (.state 0 cellsM)), .ok .reinitialized,
      .ok (.pattern (.value 0x24242424 false)), .ok (.pattern .updated), .error .staleCache,
      .ok (.pattern (.value 0x34343434 false))] := by
  rfl

end FailureTransitions
