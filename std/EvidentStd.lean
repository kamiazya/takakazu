-- SPDX-License-Identifier: MIT OR Apache-2.0
import EvidentStd.Contract
import EvidentStd.Assurance

/-!
# evident-std

The standard library that models import, named evident-std (a working name until the
final public name is chosen), namespace `EvidentStd`:

* `EvidentStd.Contract`: the contract language, that is the meaning of requires and
  ensures, the predicate vocabulary and the soundness statement that a model proves.
* `EvidentStd.Assurance`: claims about generated code and their statuses (a partial
  order), how a conclusion's status and assumptions follow from its premises, and the
  check of a set of claims against a requirement profile, with its soundness,
  completeness and monotonicity.

It depends on Lean core only, and not on the generator.
-/
