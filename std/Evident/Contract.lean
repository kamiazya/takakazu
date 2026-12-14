-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Contract

/-!
# Contracts

The entry module of the contract language. Supported short names: `Evident.StatePred` and
`Evident.Contract`, with what dot notation reaches through them (`StatePred.holds`,
`StatePred.all`, `Contract.Sound`). Every other name is reached by its canonical name in
`Evident.Verification` (module `Evident.Verification.Contract`).
-/

namespace Evident

export Evident.Verification (StatePred Contract)

end Evident
