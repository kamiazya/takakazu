-- SPDX-License-Identifier: MIT OR Apache-2.0
import EvidentStd.Contract
import EvidentStd.Assurance

/-!
# evident-std: deprecated names

The modules `EvidentStd.Contract` and `EvidentStd.Assurance` moved to `Evident`: the
definitions and theorems are in `Evident.Verification.Contract` and
`Evident.Verification.Assurance`, with the entry modules `Evident.Contract` and
`Evident.Assurance`. The `EvidentStd` modules keep the old names as deprecated aliases until no
downstream consumer uses them. New code imports `Evident`.
-/
