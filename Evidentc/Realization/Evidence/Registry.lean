import Lean

/-!
# Evidence: the record of generated constants

`#generate_with_evidence … as name` (`Evidentc.Realization.Evidence.Gate`) records each constant
it adds in `Internal.generatedExt`, which persists across imports; `#verify_generated` reads
it. The extension is in the namespace `Internal` rather than private because the command's
module is another; a metaprogram can write it (a trust boundary, set out in `Gate`). No theorem
is stated here: the record is meta-level.
-/

namespace Evidentc.Realization.Evidence

open Lean

/-- What `#generate_with_evidence job as name` records on acceptance: the constant's name, the
digest it holds and the job. -/
structure GeneratedRecord where
  name : Name
  digest : String
  job : Name
  deriving Inhabited

/-- **The record of generated constants**, persistent across imports and written by
`#generate_with_evidence … as name` alone in this library. -/
initialize Internal.generatedExt :
    SimplePersistentEnvExtension GeneratedRecord (NameMap GeneratedRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m r => m.insert r.name r
    addImportedFn := fun as =>
      as.foldl (fun m a => a.foldl (fun m r => m.insert r.name r) m) {} }

end Evidentc.Realization.Evidence
