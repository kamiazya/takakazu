/-
Trial 7: the negative control "Extra axiom" (PREREGISTRATION.md, section 6.4). A scratch theorem
that uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`; `tools/axioms.py`
must flag it. It imports nothing and states nothing about F. Not elaborated when written.
Usage (from the trial package at F, in run 1): lake env lean lean/controls/ExtraAxiom.lean
-/

axiom t7ExtraAxiom : (1 : Nat) = 2

theorem t7UsesExtraAxiom : (1 : Nat) = 2 := t7ExtraAxiom

#print axioms t7UsesExtraAxiom
