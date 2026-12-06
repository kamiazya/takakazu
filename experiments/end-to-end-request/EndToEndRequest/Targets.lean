import EndToEndRequest.Request

/-!
# The Rust and WGSL targets

Each is the open adapter of `target-capabilities` with the route of `transform-composition`:
the `u32` rewrite (`rewritePass`, exact, whose precondition and postcondition are the IR check
`Ir.Program.checked`), refused with the check's diagnostic `Ir.Program.uncheckedMessage`, and
the bridge from the check to the adapter's legality, `legalFor_of_checked`. These are the only
target-specific lines of a request.
-/

namespace EndToEndRequest

open Evidentc TargetCapabilities TransformComposition

instance : DecidablePred rewritePass.pre :=
  fun p => inferInstanceAs (Decidable (p.checked = true))

/-- The open Rust adapter, after the rewrite. -/
def rustTarget : Target where
  adapter := rustOpenAdapter
  pass := rewritePass
  exact := rewritePass_exact
  decPre := inferInstance
  preMessage := Ir.Program.uncheckedMessage
  bridge _ h := legalFor_of_checked .rust h

/-- The open WGSL adapter, after the rewrite. -/
def wgslTarget : Target where
  adapter := wgslOpenAdapter
  pass := rewritePass
  exact := rewritePass_exact
  decPre := inferInstance
  preMessage := Ir.Program.uncheckedMessage
  bridge _ h := legalFor_of_checked .wgsl h

end EndToEndRequest
