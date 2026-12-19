import Evident
import Evidentc.StringEq

/-!
# Contract predicates in the targets

How each predicate of the contract language (`Evident.Verification.StatePred`) is represented in
each target. This is the only place that defines it; generators fill their templates
from these functions.

* Rust: a type whose values all satisfy the predicate (`rustType`). A parameter of that
  type enforces a `requires` predicate through the type system; a result of that type
  carries an `ensures` predicate, which the model has to prove.
* WGSL: WGSL has no such type, so a predicate is written as a condition in a comment
  (`weslText`). The Rust host path enforces a `requires` predicate with the Rust type
  before data reaches the GPU.

The meaning of each predicate is `Evident.Verification.StatePred.holds`; the texts here are not
checked against it by proof.
-/

namespace Evidentc.ContractTarget

open Evident.Verification

/-- The Rust type (in `core::num`) whose values are the 32-bit states satisfying `p`. -/
def rustType : StatePred → String
  | .nonzero => "NonZeroU32"

/-- The WGSL condition, on the `u32` variable named `v`, that states `p`. -/
def weslText : StatePred → String → String
  | .nonzero, v => s!"{v} != 0u"

end Evidentc.ContractTarget
