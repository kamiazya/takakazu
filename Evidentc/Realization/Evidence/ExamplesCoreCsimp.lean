import Evidentc.Realization.Evidence.Examples

/-!
# The gate on a `@[csimp]` replacement of a core function

A `@[csimp]` theorem is judged by its own module, not by the module of the function it replaces:
a replacement of a function of the core library, written outside it, is reached from that
function, listed, and its theorem added to the roots of the axiom check.

* Accepted: a replacement of `Nat.max` proved by `rfl` is listed as an accepted `csimp`.
* Refused: a replacement of `Nat.min` whose equation rests on an elaboration error (it leaves
  `sorryAx`) makes compiled code choose the good job where the kernel's value is the failing
  one; the axioms and the printed text both fail.

The replacements attach to `Nat.max` and `Nat.min` for every module that imports this one, so
they stay in a module of its own that nothing imports, the accepted one first, so that its job is
judged before the other replacement exists. Compiled code runs the command; the result is a test
of these inputs, not a theorem.
-/

namespace Evidentc.Realization.Evidence.ExamplesCoreCsimp

open Evidentc Evident.Computation Evidentc.Realization Evidentc.Realization.Evidence
  Evidentc.Realization.Examples Evidentc.Realization.Evidence.Examples

/-! ## Accepted: a replacement of a core function, proved -/

/-- What compiled code runs in place of `Nat.max`: the same function. -/
def fastMax (a b : Nat) : Nat := if a ≤ b then b else a

@[csimp] theorem max_fast : @Nat.max = @fastMax := rfl

/-- A job that reads `Nat.max`: the good job, in the kernel and in compiled code alike. -/
def coreCsimpAcceptedJob : Job scale needSmall wordConvention :=
  if Nat.max 3 5 = 5 then goodJob else failJob

/--
info: accept Evidentc.Realization.Evidence.ExamplesCoreCsimp.coreCsimpAcceptedJob: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6; printed text checked by mark scan, not kernel; trusted partial: Evidentc.Template.fill.go; accepted csimp: Nat.max by Evidentc.Realization.Evidence.ExamplesCoreCsimp.max_fast; accepted csimp: Evidentc.Target.codeMem by Evidentc.Target.codeMem_eq_impl
-/
#guard_msgs in
#generate_with_evidence coreCsimpAcceptedJob

/-! ## Refused: a replacement of a core function, resting on `sorryAx` -/

/-- What compiled code runs in place of `Nat.min`: a function that is not equal to it. -/
def evilMin (_ _ : Nat) : Nat := 0

/-- error: Unknown identifier `noSuchEquation` -/
#guard_msgs in
@[csimp] def min_evil : @Nat.min = @evilMin := noSuchEquation

/-- The kernel's value is the failing job; compiled code, through `evilMin`, the good one. -/
def coreCsimpJob : Job scale needSmall wordConvention :=
  if Nat.min 3 5 = 0 then goodJob else failJob

example : coreCsimpJob = failJob := rfl
#guard coreCsimpJob.choose matches .ok _
#guard failJob.choose matches .error _

/--
error: refuse Evidentc.Realization.Evidence.ExamplesCoreCsimp.coreCsimpJob: not verified: axioms fail: depends on [sorryAx]; printed text unchecked: substitution marks csimp Nat.min (its theorem Evidentc.Realization.Evidence.ExamplesCoreCsimp.min_evil depends on [sorryAx])
-/
#guard_msgs in
#generate_with_evidence coreCsimpJob

end Evidentc.Realization.Evidence.ExamplesCoreCsimp
