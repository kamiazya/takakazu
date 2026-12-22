import OfferTrial.S

/-!
# Calibrating `decide` before a run, on facts that trial 4 already recorded

Imports trial 4's `OfferTrial.S` only (no trial-6 module). Both propositions are already
established by trial 4's guard `P3.a` (`S.lean:239-243`: `x3 [r3] [k3split]` is chosen under
`p0`, `QA`, with no exclusion), so deciding them reveals no trial-6 outcome; it measures only
whether the elaborator's default recursion limit suffices for `decide` on these terms.
-/

namespace OfferTrial
open Evident.Computation Evident.Verification Evidentc Evidentc.Realization

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : Assurance.Requirement.Satisfied (x3 [r3] [k3split]).claims r3 := by decide

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : exclusions QA ((x3 [r3] [k3split]).facts p0) = [] := by decide

set_option maxRecDepth 8192 in
example : Assurance.Requirement.Satisfied (x3 [r3] [k3split]).claims r3 := by decide

set_option maxRecDepth 8192 in
example : exclusions QA ((x3 [r3] [k3split]).facts p0) = [] := by decide

-- the default (512) fails above; 1024 suffices for both
set_option maxRecDepth 1024 in
example : Assurance.Requirement.Satisfied (x3 [r3] [k3split]).claims r3 := by decide

set_option maxRecDepth 1024 in
example : exclusions QA ((x3 [r3] [k3split]).facts p0) = [] := by decide

end OfferTrial
