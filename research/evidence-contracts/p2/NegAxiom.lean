import EvidenceGen

/-!
Control H for P2: the M1 claim that `directModel`'s code computes `fixedImpl`, "proved" with
`sorry`. This file is not part of the library; `check.sh` runs it and requires `check-axioms.py`
to reject it.
-/

open EvidenceGen Evidentc.Realization Evidentc.Realization.Examples

theorem forged_computes (code : Code) : Computes wordConvention fixedImpl code := by
  sorry

#print axioms forged_computes
