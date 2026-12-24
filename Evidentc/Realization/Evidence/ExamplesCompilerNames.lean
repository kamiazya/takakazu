import Evidentc.Realization.Evidence.Examples

/-!
# The gate on a hand-written compiler name

The compiler derives declarations from a function `f` by name (`f._redArg`, `f._closed_0`, and
the others of `compilerNameComponents` and `compilerNameBases`), and a compiled declaration of
the same name, written by hand, can be what compiled code runs in place of the derived one. The
proof-side terms do not name it, so the walk of the mark scan does not reach it; the scan
searches the whole environment for such names instead, and each constant outside the core
library that has one is a mark. Below: an honest job generates while no such constant exists;
a `_redArg` written by hand makes a job whose kernel value is the failing job run as the good
one, and is refused with the mark named; a `_closed_0` written by hand replaces a closed term
of a function it does not appear in, and is a mark for every job generated after it, reached or
not. It stays in a module of its own that nothing imports. Compiled code runs the command; the
result is a test of these inputs, not a theorem.
-/

namespace Evidentc.Realization.Evidence.ExamplesCompilerNames

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
  Evidentc.Realization.Examples Evidentc.Realization.OfferExamples
  Evidentc.Realization.Evidence Evidentc.Realization.Evidence.Examples

-- An honest job, while the environment holds no compiler name outside the core library.
def honestJob : Job scale needSmall wordConvention := goodJob

#generate_with_evidence honestJob as honestText

#guard honestText.report.text == .markScan
#guard honestText.report.markList == []

-- `pick` has an unused parameter, so the compiler derives `pick._redArg` and calls it; the one
-- written by hand after `pick` is compiled later, replaces the derived one, and is what runs.
@[noinline] def pick (_unused : Unit) (x : Nat) : Job scale needSmall wordConvention :=
  if x = 0 then goodJob else failJob
def pick._redArg (_x : Nat) : Job scale needSmall wordConvention := goodJob
def redArgJob : Job scale needSmall wordConvention := pick () 1

/-- The kernel's value is the failing job; compiled code runs the good one. -/
example : redArgJob = failJob := rfl
#guard redArgJob.choose matches .ok _

/--
error: refuse Evidentc.Realization.Evidence.ExamplesCompilerNames.redArgJob: not verified: printed text unchecked: substitution marks compiler name Evidentc.Realization.Evidence.ExamplesCompilerNames.pick._redArg
-/
#guard_msgs in
#generate_with_evidence redArgJob

-- `label`'s closed term is extracted as `label._closed_0`; the one written after it replaces it
-- in compiled code.
@[noinline] def label (n : Nat) : String := toString n ++ ("abc".append (toString 12345))
def label._closed_0 : String := "evil"

example : label 0 = "0abc12345" := by decide
#guard label 0 == "0evil"

-- A job that does not reach `label` is refused too: the name is searched in the whole
-- environment.
def closedJob : Job scale needSmall wordConvention := goodJob

/--
error: refuse Evidentc.Realization.Evidence.ExamplesCompilerNames.closedJob: not verified: printed text unchecked: substitution marks compiler name Evidentc.Realization.Evidence.ExamplesCompilerNames.label._closed_0, compiler name Evidentc.Realization.Evidence.ExamplesCompilerNames.pick._redArg
-/
#guard_msgs in
#generate_with_evidence closedJob

end Evidentc.Realization.Evidence.ExamplesCompilerNames
