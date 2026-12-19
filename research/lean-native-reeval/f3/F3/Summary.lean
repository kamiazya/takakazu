import F3.CaseA
import F3.CaseB
import F3.CaseC
import F3.CaseD.Layout
import F3.Tools

/-!
# Summary queries over all of F3 (H3: no copy of a model or a proof)

The duplicate count over every F3 module except the negative control (`F3.Control.*`, which is
not imported here), and what a consumer reads for the planned `(model, need)` of cases A–C (case
D's plans are pinned in their Export modules, so that changing one Export's plan touches no
other module's pins).
-/

namespace F3.Summary
open Lean

/--
info: "[F3]: 472 declarations, 1 duplicate groups [[F3.R.Kind, F3.RefusalKind]]"
-/
#guard_msgs in
#eval Tools.duplicates [`F3]
/--
info: "[F3]: 226 definitions, 211 theorems, 35 other"
-/
#guard_msgs in
#eval Tools.countDecls [`F3]

/--
info: F3.CaseA.sum4V / F3.CaseA.need30: plan F3.CaseA.plan30 uses F3.CaseA.oneWord
F3.CaseA.sum4V / F3.CaseA.need62: plan F3.CaseA.plan62 uses F3.CaseA.twoWords
F3.CaseA.sum4V / F3.CaseA.need32o: plan F3.CaseA.plan32o uses F3.CaseA.oneWordChecked
F3.CaseA.sum4V / F3.CaseA.need64: refused (capability): no plan
F3.CaseB.mixB / F3.CaseB.needCpu: plan F3.CaseB.planCpu uses F3.CaseB.rustReal
F3.CaseB.mixB / F3.CaseB.needGpu: plan F3.CaseB.planGpu uses F3.CaseB.wgslReal
F3.CaseC.polyQ / F3.CaseC.needExact: plan F3.CaseC.plan uses F3.CaseC.hornerR
-/
#guard_msgs in
#eval do
  let ps : List (Name × Name) :=
    [(``CaseA.sum4V, ``CaseA.need30), (``CaseA.sum4V, ``CaseA.need62), (``CaseA.sum4V, ``CaseA.need32o),
     (``CaseA.sum4V, ``CaseA.need64), (``CaseB.mixB, ``CaseB.needCpu), (``CaseB.mixB, ``CaseB.needGpu),
     (``CaseC.polyQ, ``CaseC.needExact)]
  for (m, n) in ps do
    IO.println s!"{m} / {n}: {← R.planFor m n}"

end F3.Summary
