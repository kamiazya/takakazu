import Takakazu.Sha256
import Takakazu.Json
import Takakazu.Claim
import Takakazu.Fingerprint

/-!
# takakazu

The shared library of the takakazu generators. It holds what every generator needs
regardless of its model:

* `Takakazu.Sha256`: SHA-256 (FIPS 180-4), checked against standard test vectors;
* `Takakazu.Json`: the small JSON writer used for manifests;
* `Takakazu.Claim`: claims with a status, evidence and scope, their manifest rendering,
  and the requirement checker;
* `Takakazu.Fingerprint`: layers with a canonical text, their SHA-256 fingerprints and
  their manifest rendering.

It depends on Lean core only.
-/
