import LeanNativeFrontend.Axioms
import LeanNativeFrontend.M3.Chain

/-!
# M3, phase 4b: the axioms of the choice and the new theorems

The choice `choose` depends on no axiom (Q8). `#standard_axioms` fails, naming the axiom, when
a theorem uses one other than `propext`, `Classical.choice` or `Quot.sound`.
-/

namespace LeanNativeFrontend.M3

/-- info: 'LeanNativeFrontend.M3.choose' does not depend on any axioms -/
#guard_msgs in
#print axioms choose

/--
info: LeanNativeFrontend.M3.choose: []
---
info: LeanNativeFrontend.M3.fits_mono: [propext, Quot.sound]
---
info: LeanNativeFrontend.M3.Bounds.holds_width: [propext, Quot.sound]
---
info: LeanNativeFrontend.M3.choose_refuse_iff: [propext, Quot.sound]
---
info: LeanNativeFrontend.M3.choose_oneWord_inv: []
---
info: LeanNativeFrontend.M3.choose_twoWords_inv: []
---
info: LeanNativeFrontend.M3.choose_oneWord_agrees: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.choose_twoWords_agrees: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.choose_oneWord_rust: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.choose_twoWords_rust: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#standard_axioms choose fits_mono Bounds.holds_width choose_refuse_iff choose_oneWord_inv
  choose_twoWords_inv choose_oneWord_agrees choose_twoWords_agrees choose_oneWord_rust
  choose_twoWords_rust

end LeanNativeFrontend.M3
