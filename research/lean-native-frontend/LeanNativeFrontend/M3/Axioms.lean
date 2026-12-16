import LeanNativeFrontend.Axioms
import LeanNativeFrontend.M3.R3

/-!
# M3: the axioms of the agreement theorems

Uses `#standard_axioms` of `LeanNativeFrontend/Axioms.lean`: it prints the axioms of each
theorem and fails, naming the axiom, when one is not `propext`, `Classical.choice` or
`Quot.sound`.
-/

namespace LeanNativeFrontend.M3

/--
info: LeanNativeFrontend.M3.enc32_toInt: [propext, Quot.sound]
---
info: LeanNativeFrontend.M3.r2Word_agrees: [propext, Quot.sound]
---
info: LeanNativeFrontend.M3.r2_agrees: [propext, Quot.sound]
---
info: LeanNativeFrontend.M3.r2_refuses: [propext]
---
info: LeanNativeFrontend.M3.r2_meets: [propext, Quot.sound]
---
info: LeanNativeFrontend.M3.r2Word_wraps: [propext]
---
info: LeanNativeFrontend.M3.r2Program_checked: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r2Program_eval: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r2Program_agrees: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.W2.val_ofInt: [propext, Quot.sound]
---
info: LeanNativeFrontend.M3.toInt_add3: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.W2.val_add: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r3_agrees: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r3_refuses: [propext]
---
info: LeanNativeFrontend.M3.r3_meets: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.dom64_of_dom32: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r3_meets_dom32: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.dom64_of_inputs: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r2_not_meets_dom64: [propext]
-/
#guard_msgs in
#standard_axioms enc32_toInt r2Word_agrees r2_agrees r2_refuses r2_meets r2Word_wraps
  r2Program_checked r2Program_eval r2Program_agrees W2.val_ofInt toInt_add3 W2.val_add r3_agrees
  r3_refuses r3_meets dom64_of_dom32 r3_meets_dom32 dom64_of_inputs r2_not_meets_dom64

end LeanNativeFrontend.M3
