import RealizationEvidence

/-!
Control H: a promotion of tested adoption to the statement, "proved" with `sorry`. This file is
not part of any library; `check.sh` runs it and requires `check-axioms.py` to reject it.
-/

open RealizationEvidence Evidentc.Realization.Examples

theorem promote_by_sorry (cs : List Evident.Verification.Assurance.Claim)
    (x : Adopted (m := scale) cs needFullApprox wordConvention) (_ : x.level = .tested) :
    x.chosen.Statement := by
  sorry

#print axioms promote_by_sorry
