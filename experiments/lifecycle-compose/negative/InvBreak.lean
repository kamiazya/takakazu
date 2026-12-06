import LifecycleCompose

/-!
Rejected control `inv-break`: the heat lifecycle with the table `Controls.invBreak` and the
invariant `Comp.Inv P` cannot take the proof `transition_inv` of the unmutated table for its
obligation `step_inv`. check.sh requires this file to fail to elaborate, with every error on the
line marked `rejected:`.
-/

open LifecycleCompose StatefulLifecycle

def invBreakLifecycle (P : HeatGrid.Params) : Lifecycle Op Failure where
  State := Comp
  Obs := Obs
  empty := Comp.empty
  step := Controls.invBreak P
  cls _ := .unsupported
  Inv := Comp.Inv P
  empty_inv := empty_inv P
  step_inv := transition_inv -- rejected: step_inv
