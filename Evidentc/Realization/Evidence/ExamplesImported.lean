import Evidentc.Realization.Evidence.Examples

/-!
# A substituted job declared in an imported module

`importedJob` has the kernel value of a failed run (`Examples.failJob`) and is implemented by
`Examples.goodJob` in compiled code. It is declared here, in a module of its own, so that the
control in `ExamplesImportedGate` names a constant of an imported module: the mark scan reads
every constant outside the core library, whichever module declares it.

Not covered by this pair: a module under a root other than `Evidentc` (the library's build
finds modules under `Evidentc` only). The scan does not read the module's root except to skip
`Init`, `Std` and `Lean`, so another root is scanned the same way, but no control shows it.
-/

namespace Evidentc.Realization.Evidence.ExamplesImported

open Evidentc Evident.Computation Evidentc.Realization Evidentc.Realization.Examples
  Evidentc.Realization.Evidence

@[implemented_by Examples.goodJob]
def importedJob : Job scale needSmall wordConvention := Examples.failJob

end Evidentc.Realization.Evidence.ExamplesImported
