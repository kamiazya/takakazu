import Evidentc.Realization.Evidence.ExamplesImported

/-!
# The gate on a substituted job of an imported module

The control for `ExamplesImported.importedJob`: refused, with the mark named; and a job that
reads a `partial def` of an imported `Evidentc` module that `trustedPartials` does not name,
refused likewise. Compiled code
runs `#generate_with_evidence`; the result is a test of this input, not a theorem.
-/

/--
error: refuse Evidentc.Realization.Evidence.ExamplesImported.importedJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.ExamplesImported.importedJob
-/
#guard_msgs in
#generate_with_evidence Evidentc.Realization.Evidence.ExamplesImported.importedJob

-- A `partial def` of an imported module under `Evidentc` that `trustedPartials` does not name
-- (`Examples.userName`): a mark, and its `_unsafe_rec` too.
def Evidentc.Realization.Evidence.ExamplesImportedGate.importedPartialJob :
    Evidentc.Realization.Evidence.Job Evidentc.Realization.Examples.scale
      Evidentc.Realization.Examples.needSmall Evidentc.Realization.wordConvention :=
  { Evidentc.Realization.Evidence.Examples.goodJob with
    input := { Evidentc.Realization.Evidence.Examples.goodInput with
      name := Evidentc.Realization.Evidence.Examples.userName 0 } }

/--
error: refuse Evidentc.Realization.Evidence.ExamplesImportedGate.importedPartialJob: not verified: printed text unchecked: substitution marks unsafe_rec Evidentc.Realization.Evidence.Examples.userName, opaque Evidentc.Realization.Evidence.Examples.userName
-/
#guard_msgs in
#generate_with_evidence Evidentc.Realization.Evidence.ExamplesImportedGate.importedPartialJob

-- The record of a generated text persists across imports.
/--
info: verified Evidentc.Realization.Evidence.Examples.goodText: generated from Evidentc.Realization.Evidence.Examples.goodJob, sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6
-/
#guard_msgs in
#verify_generated Evidentc.Realization.Evidence.Examples.goodText
