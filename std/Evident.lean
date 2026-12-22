-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Contract
import Evident.Assurance
import Evident.Verification.Contract
import Evident.Verification.Assurance
import Evident.Numerics.Binary32
import Evident.Computation.Quality
import Evident.Computation.Realization
import Evident.Verification.EvidenceContract

/-!
# Evident

Reusable, target-independent definitions, contracts, assurance and their proofs, checked by
the Lean kernel alone. It depends on Lean core only, and not on the compiler (Evidentc).

Modules are organized in two levels:

* **Entry modules** (`Evident.<Name>`), short imports for a task, which export a curated set
  of short names: `Evident.Contract` and `Evident.Assurance`.
* **Implementation modules** (`Evident.<Area>.<...>`), which hold the canonical definitions
  and their proofs, named after the module: `Evident.Verification.Contract` (the contract
  language), `Evident.Verification.Assurance` (claims, statuses and requirement checks),
  `Evident.Numerics.Binary32` (an interface to binary32 operations and a finite model of IEEE 754
  binary32 with round-to-nearest-even on bit patterns),
  `Evident.Computation.Quality` (quality requirements over candidates, as data: hard
  constraints, objectives and the tie rule; the selection and its record are the compiler's),
  `Evident.Computation.Realization` (the relation between a model and an implementation of it,
  the accuracy a use requires, needs, and the fit of a realization to a need) and
  `Evident.Verification.EvidenceContract` (evidence held against a structural contract: the
  check that one contract gives another, claim ids computed from the contract, the current
  decision rule over such evidence and an opt-in alternative to it, with the properties that
  compare the two).

An implementation module never imports an entry module. See the skill
`.agents/skills/organizing-evident-modules` for the rules.
-/
