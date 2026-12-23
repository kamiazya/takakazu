import Evidentc.Realization.Evidence.ExamplesImported

/-!
# The gate on a substituted job of an imported module

The control for `ExamplesImported.importedJob`: refused, with the mark named. Compiled code
runs `#generate_with_evidence`; the result is a test of this input, not a theorem.
-/

/--
error: refuse Evidentc.Realization.Evidence.ExamplesImported.importedJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.ExamplesImported.importedJob
-/
#guard_msgs in
#generate_with_evidence Evidentc.Realization.Evidence.ExamplesImported.importedJob

-- The record of a generated text persists across imports.
/--
info: verified Evidentc.Realization.Evidence.Examples.goodText: generated from Evidentc.Realization.Evidence.Examples.goodJob, sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6
-/
#guard_msgs in
#verify_generated Evidentc.Realization.Evidence.Examples.goodText
