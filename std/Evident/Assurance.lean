-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Assurance

/-!
# Assurance

The entry module of claims, their statuses and the checks of requirements. Supported short
names, in `Evident.Assurance`: the types `Status`, `Claim`, `Requirement`, `Profile`, `Verdict`,
`Support`, `Conclusion` and `SupportRequirement`, and the operations `check`, `derive` and
`deriveFrom`. Theorems and every other name are reached by their canonical names in
`Evident.Verification.Assurance`.
-/

namespace Evident.Assurance

export Evident.Verification.Assurance (Status Claim Requirement Profile Verdict Support Conclusion
  SupportRequirement check derive deriveFrom)

end Evident.Assurance
