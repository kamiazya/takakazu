# float32-model-bridge

Lean core v4.36.0 gives the runtime `Float32` a logical model, `Float32.Model`
(`Init/Data/Float/Model/`): in the logic, `Float32` is a structure around a `Float32.Model`, and
`+`, `-`, `*`, `/`, `sqrt`, `fma`, negation, the comparisons and the conversions are defined
through it, while compiled code calls C. This repository has its own binary32 model on bit
patterns, `Evidentc.Binary32` (`Evidentc/Target/Binary32.lean`), whose `rne` instance of
`Binary32Ops` is the semantics of the IR's `f32` operations.

The question: do the two models agree, bit for bit, and where they do, can it be proven, so that
theorems about one can be used through the other?

## Result

They agree bit for bit on `+`, `-`, `*`, the fused multiply-add (against `fmaRef`, a
fused multiply-add written in the repository's vocabulary, since the repository has none) and the
conversion from `u32`, on every input, NaN results included: both models return the one NaN
`0x7FC00000`. These are proven. Division and square root are proven on every input whose
operands are NaNs, infinities or zeros (and, for square root, negative values), and agree on every
sample checked of the rest; their rounding of an inexact quotient or root is not proven here.
Negation differs on NaNs only. The runtime `Float32` agreed with its model on every sample.

## The two models side by side

| Core (`Float32.Model`, `UnpackedFloat`) | Repository (`Evidentc.Binary32`) |
|---|---|
| `Float32.Model`: a `UInt32` whose NaN patterns are all `0x7FC00000` (`Format.Valid`) | any `BitVec 32`; every NaN pattern is kept |
| `Float32.Model.ofBits`: every NaN read as `0x7FC00000` | identity (no reading step); `Binary32.ofBits` is a partial cast to normal patterns |
| `UnpackedFloat`: `infinity s`, `notANumber`, `zero s`, `finite s m e` (value `m · 2^e`) | `isInf`, `isNaN`, `isZero`, `signBit`, `units` (value `units · 2^-149`) |
| `Format.binary32`: 23 trailing bits, 8 exponent bits, minimum exponent `-149` | `expField`, `fracField`, units of `2^-149` |
| `roundWithAccuracy` with `Accuracy` (round and sticky bits), `roundToNearestEven` | `roundMag p q` (ties to even on `p / q` units), `ofRat` |
| `pack`: overflow to `±∞`, subnormal when the mantissa has fewer than 24 bits | `min (s · 2^23 + m) infMag`, `signed` |
| `add`, `sub`, `mul`, `div`, `sqrt` | `Binary32.add`, `sub`, `mul`, `div`, `sqrt` (`addWith ofRat`, ...) |
| `fma` | none (`fmaRef` here) |
| `neg`, `abs` | `Binary32.neg`; no `abs` |
| `ofUInt32` (and the other integer types), `ofScientific m e` | `Binary32.ofU32`, `Binary32.ofDecimal m e` (`m / 10^e`) |
| `toUInt32` (saturating: NaN to `0`, `+∞` and values from `2^32` to `2^32 - 1`) | `Binary32.toU32` (no value for NaN, infinities and values from `2^32`) |
| `lt`, `le` (`compare` on canonical unpacked forms) | `Binary32.lt`, `Binary32.le` (on `signedUnits`) |
| `minimum`, `maximum`, `minimumNumber`, `maximumNumber` | none |
| none (`Float32.floor`, `ceil`, `round` are opaque C functions) | `Binary32.trunc`, `Binary32.floor`, `Binary32.exponentField` |
| zero sign of an exact zero sum: `+0` unless both addends are `-0` | the same (`roundSum`) |

`toModel x := Float32.Model.ofBits (UInt32.ofBitVec x)` and `bits m := m.toBits.toBitVec` connect
the two.

## Claims

Proven, for every input (Lean v4.36.0, Lean core and evidentc only, no `sorry`, axioms
`propext`, `Classical.choice`, `Quot.sound` only, checked by `Axioms.lean`):

- `bits_toModel`: `bits (toModel x) = if isNaN x then nan else x`, for all `2^32` patterns.
- `pack_roundWithAccuracy_exact`: core's rounding of an exact `m · 2^e` (`m > 0`, `e` at most
  core's target exponent) packs to the repository's `ofRat` of the same value, any sign;
  `pack_round` the same for core's `round` (with its left shift), every `m > 0` and `e`.
- `add_bridge`, `sub_bridge`, `mul_bridge`: `bits (toModel x ∘ toModel y) = Binary32.∘ x y` for
  `+`, `-`, `*`, on all `2^64` pairs.
- `fma_bridge`: `bits (Float32.Model.fma (toModel x) (toModel y) (toModel z)) = fmaRef x y z` on
  all `2^96` triples. That `fmaRef` is IEEE 754 fusedMultiplyAdd under roundTiesToEven is assumed
  from its definition (`Fma.lean`), not proven; it reuses `ofRat` and the zero signs of § 6.3.
- `ofUInt32_bridge`: `bits (Float32.Model.ofUInt32 n) = Binary32.ofU32 n` for all `2^32` values.
- `neg_bridge`: `bits (-toModel x) = if isNaN x then nan else Binary32.neg x`.
- `unpacked_sub_eq_add_neg`: in core's model, `sub a b = add a b.neg` on every unpacked pair.

Proven, for every input of a class:

- `div_bridge_special`: division agrees on every pair in which an operand is a NaN, an infinity or
  a zero (`0/0`, `∞/∞`, `x/0`, `0/x`, `x/∞`, `∞/x`, NaN operands).
- `sqrt_bridge_special`: square root agrees on every input that is a NaN, an infinity, a zero (sign
  kept) or negative.

Proven for the listed inputs only, by `decide +kernel` (the kernel evaluates both models):

- `div_special`: division on the 729 ordered pairs of `special` (27 hand-picked patterns: both
  zeros, the smallest and largest subnormals, the smallest normal, `±1`, the largest finite values,
  both infinities, NaNs of both signs with several payloads, ...); `div_randomLiteral`: 576 pairs
  of 24 pseudo-random patterns.
- `sqrt_samples`: square root on 123 inputs (`special`, 48 pseudo-random patterns and their
  absolute values).
- `fma_special_slice`: 729 triples (`x` the successor of `1`, `y`, `z` in `special`).
- `lt_le_special`: `<` and `≤` on the 729 pairs of `special`.
- `toU32_samples`: on 75 inputs, core's saturating `toUInt32` equals the repository's `toU32`
  wherever the latter has a value.

Tested (`#guard` in `lake build`, the compiled and interpreted evaluator, x86_64 Linux, Lean 4.36.0;
a test on these inputs, not a proof). The inputs are `special` and 300 patterns of a xorshift32
sequence with the fixed seed `0x9E3779B9` (327 inputs):

- division: every ordered pair, 106,929 pairs; square root: 20,000 further patterns
  (seed `0x2545F491`, sign bit cleared, a third subnormal or zero);
- fused multiply-add against `fmaRef`: every triple of `special` (19,683) and of the first 40
  pseudo-random inputs (64,000);
- `<` and `≤`: 106,929 pairs; the conversion to `u32` where the repository's has a value: 327
  inputs;
- decimal literals, core's `ofScientific m (-e)` against `Binary32.ofDecimal m e`: 15 boundary
  literals (around the smallest subnormal and half of it, the largest finite value and the tie
  above it, `2^24 + 1`) and a grid of 3,000 mantissas at 8 scales (24,000). The kernel's evaluation
  of `ofScientific` went over 3 GiB of memory even on one input, so these are tests only.

No sample showed a difference other than those below.

## Where they differ

Witnesses, each decided by the kernel (`Differences.lean`):

- Negation of a NaN (`neg_nan_witness`): `-0x7FC00000` is `0xFFC00000` in the repository
  (IEEE 754 § 5.5.1 flips the sign bit) and `0x7FC00000` in core, which has no NaN sign.
- NaN payloads (`nan_payload_witness`): core's model has one NaN, so reading `0xFFC00001` gives
  `0x7FC00000`; the repository keeps the pattern (its negation is `0x7FC00001`). Every arithmetic
  operation returns `0x7FC00000` in both models, so no other result differs.
- Conversion to `u32` (`toU32_witness`): the repository gives no value for a NaN, `+∞` and `2^32`
  (where Rust and WGSL differ); core gives `0`, `2^32 - 1` and `2^32 - 1`.
- Reading bits (`ofBits_witness`): the repository's `ofBits` has no value for a subnormal pattern
  such as `0x00000001` (WGSL may flush it); core's `ofBits` reads it unchanged.

Not different: neither model flushes subnormals, both round ties to even (also at the carry into the
next binade and at the overflow threshold), and both give `+0` for an exact zero sum of addends
with different signs. These are covered by the proofs of `+`, `-`, `*` and `fma` above.

Defined in one model only, so not compared: core's `abs`, `minimum`, `maximum`, `minimumNumber`,
`maximumNumber` and the conversions from and to the other integer types; the repository's
`trunc`, `floor` and `exponentField` (core's `Float32.floor`, `ceil` and `round` are opaque).

## The runtime against its model

`Runtime.lean` compares the runtime `Float32` (C: `lean_float32_add`, ..., `sqrtf`, `fmaf`,
`fabsf`, `lean_float32_of_bits`, `lean_float32_to_bits`) with `Float32.Model` on the same inputs
(`#guard`, x86_64 Linux, Lean 4.36.0, a test, not a proof): the bit round trip on 327 inputs;
`+`, `-`, `*`, `/` on 106,929 pairs each; square root, negation, `abs` and `toUInt32` on 327 inputs
and square root on 20,000 more; `fma` on 83,683 triples; `<` and `≤` on 106,929 pairs; the
conversion from `u32` on 327 inputs; `Float32.ofScientific` (whose fast path divides in C) against
`Binary32.ofDecimal` on 27,000 literals. Every one agreed. In particular every runtime NaN read
with `Float32.toBits` was `0x7FC00000`, also for `0 / 0` and `∞ - ∞`, for which the SSE
instructions of x86_64 are documented to produce the default NaN `0xFFC00000` (not observed
directly here: only `Float32.toBits` was read), so on this machine the runtime agrees with the
model's single NaN. That the C functions compute the model on other inputs, other machines or other compilers is
assumed by Lean core, not shown here.

## What a bridge offers

- Every theorem about `Binary32.add`, `sub`, `mul`, `ofU32` and their compositions transfers to
  core's `Float32.Model` values of the form `toModel x`, and so to the logical `Float32`
  (`Float32.add a b` is `ofModel (a.toModel + b.toModel)`), by rewriting with `bits_toModel` and
  the bridges. For an arbitrary `a : Float32.Model` it also needs `toModel (bits a) = a`, which is
  not proven here: for example
  `addWith_eq_of_exact`, `mulWith_eq_of_exact` and `ofU32With_eq_of_exact` (exact operations), and
  the real-number error bounds of `experiments/binary32-real` for these operations. A Lean
  program that computes with `Float32` can then be reasoned about with the repository's theorems,
  under core's assumption that the C runtime computes the model.
- `Binary32.lean` describes core's `Float32` as opaque `@[extern]` functions (true of v4.19.0) and
  uses it only as a test oracle. From v4.36.0 the logical `Float32` has a definition, and its
  arithmetic is the repository's for `+`, `-`, `*` (proven), `fma` (proven against `fmaRef`) and `/`, `sqrt` (sampled).
- Theorems about `Binary32.div` (`div_eq_mul_of_isReciprocal`) and `Binary32.sqrt` transfer only
  once the bridges for division and square root are proven in full.
- A full bridge looks feasible. The remaining work is the inexact rounding of division and square
  root: a lemma that `roundMag p q` depends only on the quotient at the rounding position and on
  how the remainder compares with half of it, on the pattern of `pack_roundWithAccuracy_exact`
  (core encodes the same as round and sticky bits); and, for square root, that the repository's
  `natSqrt` is core's `Nat.sqrt` (both are specified by `natSqrt_spec`-style bounds). The
  latter would also prove what `Binary32.sqrtWith` states without proof: that passing `t + 1/2`
  to the rounding gives the binary32 value nearest to `√x`. The proofs written here take about
  1,400 lines; the remainder is estimated at a few hundred more, not measured.
- The bridge stops at NaN payloads: a theorem that depends on the sign or payload of a NaN result
  of `Binary32.neg` has no counterpart in core, whose model has one NaN.

## Scope and limitations

- Lean v4.36.0 only. Core's model is new; its definitions may change in a later version, and
  every proof here unfolds them.
- Division of two finite nonzero values and square root of a positive finite nonzero value are
  sampled, not proven. The comparisons, the conversion to `u32` and decimal literals are sampled,
  not proven.
- `fmaRef` is this experiment's definition; that it is IEEE 754's fusedMultiplyAdd is assumed.
- The runtime checks ran on one machine (x86_64 Linux) and say nothing about other platforms.
- The interpreted `#guard` tests trust the compiler; only the `decide +kernel` theorems and the
  proofs are checked by the kernel.

## Searched before writing

Lean core v4.36.0 (`Init/Data/Float/Model/`, `Init/Data/Float/Float32.lean`,
`Init/Data/OfScientific.lean`): `Float32.Model` and `UnpackedFloat` are defined there, and the
source says that no lemmas beyond those needed to state the operations will be added: users are
expected to prove the operations equal to a separate library and transfer lemmas. No lemma about
rounding, `pack` or `unpack` beyond `valid_pack` and the two `unpack*_packComponents` lemmas exists
in core, so every lemma here about them is new. The `Nat.log2` lemmas (`Nat.log2_eq_iff`,
`Nat.le_log2`, `Nat.log2_lt`, `Nat.log2_two_pow`) and `Nat.mod_pow_succ` are core's and are used
as they are.

## Placement

The unit is `float32-model-bridge/package`, proposed for the destination
`external-integration`: core's model would be the upstream definition, used through this bridge as
an adapter. That is a proposal, not a decision; `evidentc-core` is the alternative if the bridge is
to stay beside `Evidentc.Binary32`.

## Running

```sh
bash experiments/float32-model-bridge/check.sh
```
