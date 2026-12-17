import Float32ModelBridge.Samples

/-!
# The runtime `Float32` against its logical model

In the logic, `Float32` is `Float32.Model` (`Float32.ofModel`, `Float32.toModel`), and `+`, `-`,
`*`, `/`, `sqrt`, `fma`, negation, `abs`, the comparisons and the conversions are defined through
the model. Compiled code and `#eval` instead call C (`lean_float32_add`, `sqrtf`, `fmaf`, ...,
and `lean_float32_of_bits` / `lean_float32_to_bits` for the bit casts), which the logic does not
see. These `#guard` checks compare the two on the inputs of `Samples.lean`: the runtime result,
read with `Float32.toBits`, against the model's result for the same bits. They are tests on the
machine that runs `lake build` (in CI, x86_64 Linux), on these inputs only, not proofs.
-/

namespace Float32ModelBridge

open Evidentc Evidentc.Binary32

/-- The runtime value with these bits (C: `lean_float32_of_bits`). -/
def rt (x : BitVec 32) : Float32 := Float32.ofBits (UInt32.ofBitVec x)

/-- The bits of a runtime value (C: `lean_float32_to_bits`). -/
def rtBits (f : Float32) : BitVec 32 := f.toBits.toBitVec

-- Reading bits in and out: every NaN comes back as `0x7FC00000`, everything else unchanged, as
-- `bits_toModel` proves for the model; on the 327 inputs.
#guard inputs.all fun x => rtBits (rt x) == bits (toModel x)

-- `+`, `-`, `*`, `/` on every ordered pair of the 327 inputs, 106,929 pairs each.
#guard inputs.all fun x => inputs.all fun y =>
  rtBits (rt x + rt y) == bits (toModel x + toModel y) &&
  rtBits (rt x - rt y) == bits (toModel x - toModel y) &&
  rtBits (rt x * rt y) == bits (toModel x * toModel y) &&
  rtBits (rt x / rt y) == bits (toModel x / toModel y)

-- Square root (C: `sqrtf`), negation, `abs` (C: `fabsf`) and the conversion to `u32` on the 327
-- inputs, and square root on the 20,000 further patterns of `Samples.lean` with the sign bit
-- cleared.
#guard inputs.all fun x =>
  rtBits (rt x).sqrt == bits (toModel x).sqrt && rtBits (-rt x) == bits (-toModel x) &&
  rtBits (rt x).abs == bits (toModel x).abs && (rt x).toUInt32 == (toModel x).toUInt32
#guard (randomFrom 20000 0x2545F491).all fun x =>
  let p := x &&& 0x7FFFFFFF
  rtBits (rt p).sqrt == bits (toModel p).sqrt

-- Fused multiply-add (C: `fmaf`) on every triple of `special`, 19,683 triples, and of the first
-- 40 random inputs, 64,000 triples.
#guard special.all fun x => special.all fun y => special.all fun z =>
  rtBits (Float32.fma (rt x) (rt y) (rt z)) ==
    bits (Float32.Model.fma (toModel x) (toModel y) (toModel z))
#guard (randomInputs.take 40).all fun x => (randomInputs.take 40).all fun y =>
  (randomInputs.take 40).all fun z =>
    rtBits (Float32.fma (rt x) (rt y) (rt z)) ==
      bits (Float32.Model.fma (toModel x) (toModel y) (toModel z))

-- `<` and `≤` (C: `lean_float32_decLt`, `lean_float32_decLe`) on every ordered pair of the 327
-- inputs.
#guard inputs.all fun x => inputs.all fun y =>
  decide (rt x < rt y) == (toModel x).lt (toModel y) &&
    decide (rt x ≤ rt y) == (toModel x).le (toModel y)

-- The conversion from `u32` (C: `lean_uint32_to_float32`) on the 327 inputs read as `u32` values.
#guard inputs.all fun x =>
  rtBits (UInt32.ofBitVec x).toFloat32 == bits (Float32.Model.ofUInt32 (UInt32.ofBitVec x))

-- Decimal literals: `Float32.ofScientific m true e`, whose fast path (`m < 2^23`, `e ≤ 10`) divides
-- in C, against the repository's `ofDecimal m e`, on the grid of `Samples.lean`.
#guard (List.range 3000).all fun i => [0, 1, 5, 10, 20, 38, 45, 46, 50].all fun (e : Nat) =>
  let m := i * 7919 + i * i * 104729
  rtBits (Float32.ofScientific m true e) == Binary32.ofDecimal m e

end Float32ModelBridge
