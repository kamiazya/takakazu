-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Contract
import Evident.Assurance
import Evident.Verification.Contract
import Evident.Verification.Assurance

/-!
# Evident

Reusable, target-independent definitions, contracts, assurance and their proofs, checked by
the Lean kernel alone. It depends on Lean core only, and not on the compiler (Evidentc).

Modules are organized in two levels:

* **Entry modules** (`Evident.<Name>`), short imports for a task, which export a curated set
  of short names: `Evident.Contract` and `Evident.Assurance`.
* **Implementation modules** (`Evident.<Area>.<...>`), which hold the canonical definitions
  and their proofs, named after the module: `Evident.Verification.Contract` (the contract
  language) and `Evident.Verification.Assurance` (claims, statuses and requirement checks).

An implementation module never imports an entry module. See the skill
`.agents/skills/organizing-evident-modules` for the rules.
-/
