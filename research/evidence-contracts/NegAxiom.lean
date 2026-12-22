import EvidenceContracts

/-!
Control H: proof-kind evidence for a false contract (`fixedImpl` exact on `[0, 65535]`, false at
10), "proved" with `sorry`. This file is not part of any library; `check.sh` runs it and requires
`check-axioms.py` to reject it.
-/

open EvidenceContracts

theorem forged_holds : (ct hFixed .exact 0 65535).Holds := by
  sorry

#print axioms forged_holds
