import LeanNativeFrontend.Axioms
import LeanNativeFrontend.M3.Boundary
import LeanNativeFrontend.M3.Select

/-!
# M3, phase 4: the axioms of the new theorems

As `M3/Axioms.lean`: `#standard_axioms` fails, naming the axiom, when one is not `propext`,
`Classical.choice` or `Quot.sound`.
-/

namespace LeanNativeFrontend.M3

/--
info: LeanNativeFrontend.M3.r3Program_checked: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r3Program_eval: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r3Word_val: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r3Program_agrees: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.q2_inputs_fit: []
---
info: LeanNativeFrontend.M3.q2_outside: []
---
info: LeanNativeFrontend.M3.q2_r2: [propext]
---
info: LeanNativeFrontend.M3.q2_r3: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.dom32_stricter: []
---
info: LeanNativeFrontend.M3.q3_word: [propext, Quot.sound]
---
info: LeanNativeFrontend.M3.q3_program: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.dom32_of_fits30: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.dom64_of_fits62: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.not_dom32_of_fits31: []
---
info: LeanNativeFrontend.M3.select_sound: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.select_refuse_iff: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.select_dom32: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.select_dom64: [propext, Classical.choice, Quot.sound]
---
info: LeanNativeFrontend.M3.r3_not_meets_inputs64: [propext]
---
info: LeanNativeFrontend.M3.r2_not_meets_inputs64: [propext]
---
info: LeanNativeFrontend.M3.select_inputs64: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#standard_axioms r3Program_checked r3Program_eval r3Word_val r3Program_agrees q2_inputs_fit
  q2_outside q2_r2 q2_r3 dom32_stricter q3_word q3_program dom32_of_fits30 dom64_of_fits62
  not_dom32_of_fits31 select_sound select_refuse_iff select_dom32 select_dom64
  r3_not_meets_inputs64 r2_not_meets_inputs64 select_inputs64

end LeanNativeFrontend.M3
