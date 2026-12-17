import Float32ModelBridge.Ops

/-!
# Where the two models differ, with witnesses

Each theorem gives one input on which core's `Float32.Model` and the repository's
`Evidentc.Binary32` give different results, decided by the kernel. Results that only one model
defines (core's `abs`, `minimum`, `maximum`, `minimumNumber`, `maximumNumber`, conversions to and
from the other integer types; the repository's `trunc`, `floor`, `exponentField`) are listed in the
README, not here.
-/

namespace Float32ModelBridge

open Evidentc Evidentc.Binary32

/-- **Negation of a NaN**: the repository flips the sign bit (`0xFFC00000`), core returns its one
NaN `0x7FC00000`, which has no sign. Both are NaNs (`neg_bridge` proves this is the only
difference). -/
theorem neg_nan_witness :
    bits (-toModel 0x7FC00000) = 0x7FC00000 ∧ Binary32.neg 0x7FC00000 = 0xFFC00000 := by
  decide +kernel

/-- **NaN payloads**: core's model has one NaN; reading a pattern with another payload or sign
gives `0x7FC00000` (`bits_toModel`). The repository keeps every pattern, so its negation keeps
the payload. -/
theorem nan_payload_witness :
    bits (toModel 0xFFC00001) = 0x7FC00000 ∧ Binary32.neg 0xFFC00001 = 0x7FC00001 ∧
      isNaN 0xFFC00001 = true := by
  decide +kernel

/-- **Conversion to `u32`**: the repository leaves a NaN, an infinity and a value from `2^32` up
without a value, where Rust and WGSL differ; core saturates (`0` for a NaN and `-∞`, `2^32 - 1`
for `+∞` and `2^32`). -/
theorem toU32_witness :
    Binary32.toU32 0x7FC00000 = none ∧ (toModel 0x7FC00000).toUInt32 = 0 ∧
      Binary32.toU32 0x7F800000 = none ∧ (toModel 0x7F800000).toUInt32 = 0xFFFFFFFF ∧
      Binary32.toU32 0xFF800000 = none ∧ (toModel 0xFF800000).toUInt32 = 0 ∧
      Binary32.toU32 0x4F800000 = none ∧ (toModel 0x4F800000).toUInt32 = 0xFFFFFFFF := by
  decide +kernel

/-- **Reading bits**: the repository's `ofBits` has a value on normal patterns only (WGSL may
flush a subnormal); core's `ofBits` reads every pattern, the smallest subnormal unchanged. -/
theorem ofBits_witness :
    Binary32.ofBits 0x00000001 = none ∧ bits (Float32.Model.ofBits 0x00000001) = 0x00000001 := by
  decide +kernel

end Float32ModelBridge
