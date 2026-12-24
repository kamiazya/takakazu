import Evidentc.Realization.Evidence.Examples

/-!
# The gate on a `@[csimp]` replacement no longer attached

`attribute [local csimp] e` inside a section attaches `e` until the section ends; code compiled
inside keeps the replacement afterwards, while the attribute is gone from the environment. The
mark scan therefore does not read the attribute: every constant whose type is `@f = @g`, for a
function `f` reached, is a possible replacement, listed and its axioms checked.

* Accepted: an equation `@Nat.max = @fastMax` proved by `rfl` and never given the attribute is
  listed, a harmless false positive.
* Refused: a `local` replacement of `Nat.min` whose equation rests on an elaboration error (it
  leaves `sorryAx`), in a section that is then closed: the job compiled inside it, and a job
  outside it that calls a helper compiled inside it, are both refused.

The equations stay in a module of its own that nothing imports, the accepted one first.
Compiled code runs the command; the result is a test of these inputs, not a theorem.
-/

namespace Evidentc.Realization.Evidence.ExamplesLocalCsimp

open Evidentc Evident.Computation Evidentc.Realization Evidentc.Realization.Evidence
  Evidentc.Realization.Examples Evidentc.Realization.Evidence.Examples

/-! ## Accepted: an equation of the shape, without the attribute -/

def fastMax (a b : Nat) : Nat := if a ≤ b then b else a

theorem max_eq_fastMax : @Nat.max = @fastMax := rfl

def maxJob : Job scale needSmall wordConvention :=
  if Nat.max 3 5 = 5 then goodJob else failJob

/--
info: accept Evidentc.Realization.Evidence.ExamplesLocalCsimp.maxJob: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6; printed text checked by mark scan, not kernel; trusted partial: Evidentc.Template.fill.go; accepted csimp: Nat.max by Evidentc.Realization.Evidence.ExamplesLocalCsimp.max_eq_fastMax; accepted csimp: Evidentc.Target.codeMem by Evidentc.Target.codeMem_eq_impl
-/
#guard_msgs in
#generate_with_evidence maxJob

/-! ## Refused: a `local` replacement in a closed section -/

def evilMin (_ _ : Nat) : Nat := 0

/-- error: Unknown identifier `noSuchEquation` -/
#guard_msgs in
def min_evil : @Nat.min = @evilMin := noSuchEquation

section
attribute [local csimp] min_evil

/-- Compiled under the replacement: compiled code reads `Nat.min 3 5` as `0`. -/
def localJob : Job scale needSmall wordConvention :=
  if Nat.min 3 5 = 0 then goodJob else failJob

/-- A helper compiled under the replacement. -/
def helperMin (a b : Nat) : Nat := Nat.min a b

end

/-- Compiled after the section, through the helper compiled inside it. -/
def helperJob : Job scale needSmall wordConvention :=
  if helperMin 3 5 = 0 then goodJob else failJob

-- The kernel's values are the failing job; compiled code chooses the good one.
example : localJob = failJob := rfl
example : helperJob = failJob := rfl
#guard localJob.choose matches .ok _
#guard helperJob.choose matches .ok _

/--
error: refuse Evidentc.Realization.Evidence.ExamplesLocalCsimp.localJob: not verified: axioms fail: depends on [sorryAx]; printed text unchecked: substitution marks csimp Nat.min (its theorem Evidentc.Realization.Evidence.ExamplesLocalCsimp.min_evil depends on [sorryAx])
-/
#guard_msgs in
#generate_with_evidence localJob

/--
error: refuse Evidentc.Realization.Evidence.ExamplesLocalCsimp.helperJob: not verified: axioms fail: depends on [sorryAx]; printed text unchecked: substitution marks csimp Nat.min (its theorem Evidentc.Realization.Evidence.ExamplesLocalCsimp.min_evil depends on [sorryAx])
-/
#guard_msgs in
#generate_with_evidence helperJob

end Evidentc.Realization.Evidence.ExamplesLocalCsimp
