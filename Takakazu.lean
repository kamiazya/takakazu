import Takakazu.Sha256
import Takakazu.Json
import Takakazu.Claim
import Takakazu.Fingerprint
import Takakazu.Template
import Takakazu.Target.Rust
import Takakazu.Target.Wgsl

/-!
# takakazu

The shared library of the takakazu generators. It holds what generators share
regardless of their model:

* `Takakazu.Sha256`: SHA-256 (FIPS 180-4), checked against standard test vectors;
* `Takakazu.Json`: the small JSON writer used for manifests;
* `Takakazu.Claim`: claims with a status, evidence and scope, their manifest rendering,
  and the requirement checker;
* `Takakazu.Fingerprint`: layers with a canonical text, their SHA-256 fingerprints and
  their manifest rendering;
* `Takakazu.Template`: `$name` placeholder templates, used by the printers;
* `Takakazu.Target.Rust` (namespace `Takakazu.Rust`): a Rust AST for a small `u32`
  subset, its semantics on `BitVec 32` and its printer;
* `Takakazu.Target.Wgsl` (namespace `Takakazu.Wgsl`): a WGSL AST for a small `u32`
  subset, its semantics on `BitVec 32` and its printer.

Lowerings from a model to a target AST stay with the generator that defines the model.

It depends on Lean core only.
-/
