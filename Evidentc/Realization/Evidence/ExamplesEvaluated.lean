import Evidentc.Realization.Evidence.Examples

/-!
# The gate on a substitution of the constant it evaluates

`#generate_with_evidence` evaluates `Job.choose`, so `Job.choose` is a root of its axioms and of
its mark scan. The control: a `@[csimp]` replacement of `Job.choose` whose equation rests on an
elaboration error (it leaves `sorryAx`) is a mark, and the good job, which every other check
accepts, is refused with it named. The replacement attaches to `Job.choose` for every module
that imports this one, so it stays in a module of its own that nothing imports. Compiled code
runs the command; the result is a test of this input, not a theorem.
-/

namespace Evidentc.Realization.Evidence.ExamplesEvaluated

open Evidentc Evident.Computation Evidentc.Realization Evidentc.Realization.Evidence

/-- What compiled code runs in place of `Job.choose`: here the same evaluation. -/
def chooseAgain {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (job : Job m need conv) : Except String (Nat × Accepted) :=
  job.choose

/-- error: Unknown identifier `noSuchEquation` -/
#guard_msgs in
@[csimp] def choose_eq : @Job.choose = @chooseAgain := noSuchEquation

/--
error: refuse Evidentc.Realization.Evidence.Examples.goodJob: not verified: axioms fail: depends on [sorryAx]; printed text unchecked: substitution marks csimp Evidentc.Realization.Evidence.Job.choose (its theorem Evidentc.Realization.Evidence.ExamplesEvaluated.choose_eq depends on [sorryAx])
-/
#guard_msgs in
#generate_with_evidence Examples.goodJob

end Evidentc.Realization.Evidence.ExamplesEvaluated
