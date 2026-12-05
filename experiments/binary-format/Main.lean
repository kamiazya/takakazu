import BinaryFormat
import Evidentc.Claim

/-!
Generator of the test vectors and of the manifest of the binary-format experiment.

`vectors` prints one line per function and input: `NAME A B OUT`. `A` and `B` are bit patterns
in hexadecimal, with as many digits as the type has (`B` is `-` for a function of one
argument), and `OUT` is the bit pattern of the result, or `nan` for a NaN (the model has one
NaN; a target's NaN may have any sign and payload). Each output is computed from the generic
definitions of `BinaryFormat` (compiled Lean) at the formats `binary16`, `binary32` and
`binary64` with round to nearest, ties to even: `add`, `sub`, `mul`, `div`, `convert` and
`roundRat`. `vectors_cpu.rs` compares the lines with Rust's `f64` and `f32` and with a
binary16 reference written in Rust.

`vectors-mutant NAME` prints the same lines from a deliberately wrong model (another rounding
direction, or formats with `emin` and `emax` one too large), on the same inputs; `check.sh`
requires `vectors_cpu.rs` to reject each of them.

Usage: `lake exe generate (vectors | vectors-mutant NAME | manifest)`.

The theorems named in the manifest are listed in `Axioms.lean`; `check.sh` fails if a proven
claim names a theorem that is not there.
-/

open BinaryFormat Evidentc

/-- `n` in hexadecimal, with at least `digits` digits. -/
def hexN (digits n : Nat) : String :=
  let s := String.mk (Nat.toDigits 16 n)
  "".pushn '0' (digits - s.length) ++ s

/-- The formats and the rounding direction that the vectors are computed with. -/
structure Setup where
  f16 : Format
  f32 : Format
  f64 : Format
  mode : Mode

/-- The model under test. -/
def std : Setup := ⟨binary16, binary32, binary64, .nearestEven⟩

/-- Deliberately wrong models: negative controls of the comparison with Rust. -/
def mutantSetups : List (String × Setup) := [
  ("toward-zero", { std with mode := .towardZero }),
  ("toward-positive", { std with mode := .towardPositive }),
  ("toward-negative", { std with mode := .towardNegative }),
  ("emin-off-by-one", ⟨⟨11, -13, 16, 5⟩, ⟨24, -125, 128, 8⟩, ⟨53, -1021, 1024, 11⟩, .nearestEven⟩)]

/-- The output column. -/
def outText (F : Format) (v : Val) : String :=
  if v.isNaN then "nan" else hexN (F.width / 4) (encode F v)

/-- SplitMix64 on natural numbers below `2^64`: the next state and the output. -/
def splitmix64 (s : Nat) : Nat × Nat :=
  let s := (s + 0x9E3779B97F4A7C15) % 2 ^ 64
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB % 2 ^ 64
  (s, z ^^^ (z >>> 31))

/-- `n` draws of SplitMix64 from the seed `s`. -/
def draws : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => let (s, r) := splitmix64 s; r :: draws n s

/-- Boundary patterns of a format (always the standard one): both zeros, the smallest and
largest subnormals, the smallest normal values, `0.5`, values around `1`, `1.5`, `2`, `3`,
`2^(prec-1)`, `2^prec` and its successor, `2^emax`, the largest finite value, the infinities, a
quiet and a signalling NaN, and the values nearest to `0.1` and `1/3`; each with both signs. -/
def edges (F : Format) : List Nat :=
  let P := 2 ^ (F.prec - 1)
  let B := 2 ^ F.ebits
  let bias := B / 2 - 1
  let pos := [0, 1, 2, P - 1, P, P + 1, (bias - 1) * P, bias * P - 1, bias * P, bias * P + 1,
    bias * P + P / 2, (bias + 1) * P, (bias + 1) * P + P / 2, (bias + F.prec - 1) * P,
    (bias + F.prec) * P, (bias + F.prec) * P + 1, (B - 2) * P, (B - 1) * P - 1, (B - 1) * P,
    (B - 1) * P + P / 2, (B - 1) * P + 1,
    encode F (roundRat F .nearestEven false 1 10), encode F (roundRat F .nearestEven false 1 3)]
  pos ++ pos.map (· + P * B)

/-- A pseudo-random pattern of the class `cls` from two draws: `0` any bits; `1` an exponent
within 4 of that of `1`; `2` a subnormal or one of the three smallest binades; `3` an exponent
within 2 of that of `1` and at most four significand bits (so that sums and products are often
exact or ties); `4` one of the three largest binades. -/
def genWord (F : Format) (cls r₁ r₂ : Nat) : Nat :=
  let P := 2 ^ (F.prec - 1)
  let B := 2 ^ F.ebits
  let bias := B / 2 - 1
  let sign := (r₁ >>> 63) * P * B
  let frac := r₁ % P
  match cls with
  | 0 => r₁ % (2 * P * B)
  | 1 => sign + (bias - 4 + r₂ % 9) * P + frac
  | 2 => sign + (r₂ % 4) * P + frac
  | 3 =>
    let k := F.prec - 1 - ((r₂ >>> 8) % 4 + 1)
    sign + (bias - 2 + r₂ % 5) * P + (frac >>> k) <<< k
  | _ => sign + (B - 2 - r₂ % 3) * P + frac

/-- The number of pseudo-random pairs per format. -/
def randomPairs : Nat := 1500

/-- The operand pairs of a format: every ordered pair of boundary patterns, then pseudo-random
pairs covering every pair of classes. -/
def pairs (F : Format) (seed : Nat) : List (Nat × Nat) :=
  let es := edges F
  let rs := draws (4 * randomPairs) seed
  let rec go : Nat → List Nat → List (Nat × Nat)
    | n, a :: b :: c :: d :: rest =>
      (genWord F (n % 5) a b, genWord F (n / 5 % 5) c d) :: go (n + 1) rest
    | _, _ => []
  (es.flatMap fun a => es.map fun b => (a, b)) ++ go 0 rs

/-- The number of pseudo-random inputs of each conversion. -/
def randomSingles : Nat := 500

/-- Pseudo-random patterns of a format, the classes in turn. -/
def singles (F : Format) (seed : Nat) : List Nat :=
  let rec go : Nat → List Nat → List Nat
    | n, a :: b :: rest => genWord F (n % 5) a b :: go (n + 1) rest
    | _, _ => []
  go 0 (draws (2 * randomSingles) seed)

/-- Patterns of the wider format `W` at and next to the midpoints between neighbours of the
narrower format `N` (the ties of a narrowing conversion, and the overflow threshold), of both
signs: for each finite positive pattern `h` of `N` given, the midpoint of `h` and its
successor, or `h` plus half the distance to its predecessor when the successor is an infinity,
and the two patterns of `W` next to it. Computed with the standard model. -/
def midpoints (N W : Format) (hs : List Nat) : List Nat :=
  let widen (h : Nat) : Val := convert N W .nearestEven (decode N h)
  let half : Val := roundRat W .nearestEven false 1 2
  let top := (2 ^ N.ebits - 1) * 2 ^ (N.prec - 1)
  let sign := 2 ^ (W.width - 1)
  (hs.filter fun h => 0 < h ∧ h < top).flatMap fun h =>
    let mid :=
      if h + 1 < top then mul W .nearestEven (add W .nearestEven (widen h) (widen (h + 1))) half
      else add W .nearestEven (widen h)
        (mul W .nearestEven (sub W .nearestEven (widen h) (widen (h - 1))) half)
    let b := encode W mid
    [b - 1, b, b + 1, sign + b - 1, sign + b, sign + b + 1]

/-- The patterns of `N` whose upper midpoints are taken: its positive boundary patterns and
pseudo-random ones. -/
def midpointSources (N : Format) (seed : Nat) : List Nat :=
  let top := 2 ^ (N.width - 1)
  (edges N).filter (· < top) ++ ((singles N seed).take 150).map (· % top)

/-- Inputs of the conversions from `u64`. -/
def u64Inputs : List Nat :=
  let fixed := [0, 1, 2, 2 ^ 11, 2 ^ 11 + 1, 2 ^ 24 - 1, 2 ^ 24, 2 ^ 24 + 1, 2 ^ 24 + 2,
    2 ^ 24 + 3, 2 ^ 25 + 2, 2 ^ 25 + 6, 2 ^ 53 - 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 53 + 2, 2 ^ 53 + 3,
    2 ^ 54 + 2, 2 ^ 54 + 6, 2 ^ 63, 2 ^ 63 + 2 ^ 10, 2 ^ 63 + 2 ^ 10 + 1, 2 ^ 64 - 2 ^ 11,
    2 ^ 64 - 2 ^ 10, 2 ^ 64 - 2 ^ 10 - 1, 2 ^ 64 - 2 ^ 40, 2 ^ 64 - 2 ^ 39, 2 ^ 64 - 1]
  let rec go : List Nat → List Nat
    | a :: b :: rest => a >>> (b % 64) :: go rest
    | _ => []
  fixed ++ go (draws 600 0x7536)

/-- The vector lines for a setup. The inputs do not depend on the setup. -/
def lines (s : Setup) : List String :=
  let fmts : List (String × Format × Format × Nat) :=
    [("f16", binary16, s.f16, 0xF16), ("f32", binary32, s.f32, 0xF32), ("f64", binary64, s.f64, 0xF64)]
  let ops : List (String × (Format → Mode → Val → Val → Val)) :=
    [("add", add), ("sub", sub), ("mul", mul), ("div", div)]
  let binary := fmts.flatMap fun (name, F₀, F, seed) =>
    let ps := pairs F₀ seed
    let d := F₀.width / 4
    ops.flatMap fun (op, f) => ps.map fun (a, b) =>
      s!"{name}_{op} {hexN d a} {hexN d b} {outText F (f F s.mode (decode F a) (decode F b))}"
  let conv (name : String) (A₀ A B : Format) (xs : List Nat) : List String :=
    xs.map fun x =>
      s!"{name} {hexN (A₀.width / 4) x} - {outText B (convert A B s.mode (decode A x))}"
  let src (F : Format) (seed : Nat) : List Nat := edges F ++ singles F seed
  let conversions :=
    conv "f16_to_f32" binary16 s.f16 s.f32 (src binary16 0xA1) ++
    conv "f16_to_f64" binary16 s.f16 s.f64 (src binary16 0xA2) ++
    conv "f32_to_f64" binary32 s.f32 s.f64 (src binary32 0xA3) ++
    conv "f32_to_f16" binary32 s.f32 s.f16
      (src binary32 0xA4 ++ midpoints binary16 binary32 (midpointSources binary16 0xB4)) ++
    conv "f64_to_f16" binary64 s.f64 s.f16
      (src binary64 0xA5 ++ midpoints binary16 binary64 (midpointSources binary16 0xB5)) ++
    conv "f64_to_f32" binary64 s.f64 s.f32
      (src binary64 0xA6 ++ midpoints binary32 binary64 (midpointSources binary32 0xB6))
  let ints :=
    u64Inputs.map (fun n =>
      s!"u64_to_f64 {hexN 16 n} - {outText s.f64 (roundRat s.f64 s.mode false n 1)}") ++
    u64Inputs.map (fun n =>
      s!"u64_to_f32 {hexN 16 n} - {outText s.f32 (roundRat s.f32 s.mode false n 1)}")
  binary ++ conversions ++ ints

/-- The number of vector lines. -/
def vectorCount : Nat := (lines std).length

/-- The vector lines whose result is the model's NaN, written `nan`. -/
def nanCount : Nat := ((lines std).filter (·.endsWith " nan")).length

/-- The number of functions in the vectors. -/
def functionCount : Nat := 3 * 4 + 6 + 2

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @round_canonical
example := @round_of_not_overflows
example := @round_of_overflows
example := @roundUnits_nearest
example := @roundSig_tie_even
example := @round_tie_even
example := @roundUnits_within
example := @roundUnits_towardZero
example := @roundUnits_towardNegative
example := @roundUnits_towardPositive
example := @round_exact
example := @round_exact_iff
example := @round_mul_right
example := @roundUnits_mono
example := @round_mono
example := @round_neg
example := @fields_pack
example := @pack_fields
example := @decode_canonical
example := @decode_encode
example := @encode_decode
example := @add_canonical
example := @sub_canonical
example := @mul_canonical
example := @div_canonical
example := @convert_canonical
example := @laws
example := @binary16_laws
example := @binary32_laws
example := @binary64_laws
example := @binary32_unit
example := @dec_cases
example := @enc_dec
example := @dec_neg
example := @encode_round
example := @ofRat_agrees
example := @add_agrees
example := @sub_agrees
example := @mul_agrees
example := @div_agrees
example := @binary16_boundaries
example := @binary32_boundaries
example := @binary64_boundaries
example := @directed_examples
example := @zero_sum_sign
example := @convert_examples
example := @coarse_examples
example := @emin_off_by_one
example := @binary16_differs_from_binary32
example := @encoding_hypotheses_needed
example := @directions_differ

def claims : List Claim := [
  ⟨"format_parameters", .proven, "BinaryFormat.Format, BinaryFormat.Val, BinaryFormat.Canonical, BinaryFormat.round, BinaryFormat.decode, BinaryFormat.encode (definitions); BinaryFormat.laws",
    "a binary floating-point format is a precision, an exponent range emin and emax and an exponent field width (radix 2 only); values are a NaN, two infinities and finite values with a sign, an integer significand and an exponent, so signed zeros and subnormals are values like the others; rounding takes one of four directions (roundTiesToEven, roundTowardZero, roundTowardNegative, roundTowardPositive) as a parameter. Every definition and every theorem named in generic_rounding and generic_encoding is stated for an arbitrary format and proven once, with Lean core only: the model modules (Format, Round, Encoding, Ops, Laws) import no mathlib and nothing of evidentc; the comparison with Evidentc.Binary32, the examples and the program that prints the claims do import evidentc"⟩,
  ⟨"generic_rounding", .proven, "BinaryFormat.round_canonical, BinaryFormat.round_of_not_overflows, BinaryFormat.round_of_overflows, BinaryFormat.roundUnits_nearest, BinaryFormat.roundSig_tie_even, BinaryFormat.round_tie_even, BinaryFormat.roundUnits_within, BinaryFormat.roundUnits_towardZero, BinaryFormat.roundUnits_towardNegative, BinaryFormat.roundUnits_towardPositive, BinaryFormat.round_exact, BinaryFormat.round_exact_iff, BinaryFormat.round_mul_right, BinaryFormat.roundUnits_mono, BinaryFormat.round_mono, BinaryFormat.round_neg",
    "for every format with at least one significand bit, every sign and every fraction p / q of units (q > 0 where stated): the result of rounding is a value of the format; unless the value rounded with an unbounded exponent is at least 2^(emax + 1) it is that value, and otherwise the infinity or the largest finite value that the direction prescribes; that value is within half a unit in the last place of p / q under roundTiesToEven, and when p / q is exactly halfway between two neighbours the significand chosen is even (also in the finite result, for at least two significand bits), strictly within one unit in every direction, and on the prescribed side under the three directed ones; a value of the format rounds to itself in every direction and a result is exact only for a value of the format; rounding depends only on the value of the fraction; for a fixed sign and direction the magnitude of the result is monotone in p / q, overflow included; rounding -x is the negation of rounding x in the opposite direction. Statements are in ℕ with the inequalities multiplied by q; the unit in the last place is that of the binade of p / q with an unbounded exponent"⟩,
  ⟨"generic_encoding", .proven, "BinaryFormat.fields_pack, BinaryFormat.pack_fields, BinaryFormat.decode_canonical, BinaryFormat.decode_encode, BinaryFormat.encode_decode",
    "for every valid format (at least two significand bits and emax - emin + 3 = 2^ebits, which forces emin < emax): a decoded bit pattern is a value of the format; every value of the format comes back from its encoding; every pattern below 2^width that is not a NaN comes back from its value. NaN patterns do not: the model has one NaN, without sign or payload, and encodes it as the positive quiet NaN with a zero payload"⟩,
  ⟨"generic_operations", .proven, "BinaryFormat.add, BinaryFormat.sub, BinaryFormat.mul, BinaryFormat.div, BinaryFormat.convert (definitions); BinaryFormat.add_canonical, BinaryFormat.sub_canonical, BinaryFormat.mul_canonical, BinaryFormat.div_canonical, BinaryFormat.convert_canonical",
    "addition, subtraction, multiplication, division and conversion between two formats are defined for every format and direction as the exact result rounded, with the NaN, infinity and division by zero cases written out and the sign of an exact zero sum of IEEE 754 § 6.3 (including -0 under roundTowardNegative). What is proven of them for every format is only that each result is a value of the format; that each finite result is the rounding of the exact result holds by definition, so the theorems of generic_rounding apply to it, but no theorem here states an error bound per operation"⟩,
  ⟨"instances_without_new_proof", .proven, "BinaryFormat.laws, BinaryFormat.binary16_laws, BinaryFormat.binary32_laws, BinaryFormat.binary64_laws",
    "BinaryFormat.Laws F collects the statements of generic_rounding, generic_encoding and the closure of the operations and of conversion into F, for a format F; it is proven once for every valid format, and its instances at binary16, binary32 and binary64 are that proof applied to the format, the only new fact being that the format is valid, which the kernel decides"⟩,
  ⟨"binary32_decoding_agrees", .proven, "BinaryFormat.dec_cases, BinaryFormat.binary32_unit, BinaryFormat.enc_dec, BinaryFormat.dec_neg",
    "for every one of the 2^32 bit patterns, the generic model at binary32 and Evidentc.Binary32 agree on what it is: a NaN in both (Evidentc.Binary32.isNaN), or an infinity in both with the same sign, or finite in both with the same sign (signBit), the same magnitude in units (units) and zero in both or neither (isZero); one unit is 2^-149 in both; every pattern that is not a NaN is the encoding of its generic value; flipping the sign bit (Evidentc.Binary32.neg) is the generic negation"⟩,
  ⟨"binary32_rounding_agrees", .proven, "BinaryFormat.ofRat_agrees, BinaryFormat.encode_round",
    "for every sign and all natural numbers p and q (q = 0 included, where both models compute the same thing from Lean's division by zero), the encoding of the generic rounding of ±p / q units of 2^-149 to binary32 with roundTiesToEven is the pattern Evidentc.Binary32.ofRat returns. So Evidentc.Binary32.ofU32 and ofDecimal, which are ofRat of a fraction, are the generic rounding of that fraction. Only roundTiesToEven: Evidentc.Binary32 has no other direction"⟩,
  ⟨"binary32_operations_agree", .proven, "BinaryFormat.add_agrees, BinaryFormat.sub_agrees, BinaryFormat.mul_agrees, BinaryFormat.div_agrees",
    "for every pair of 32-bit patterns (NaNs, infinities, zeros of both signs and subnormals included), the encoding of the generic add, sub, mul and div at binary32 with roundTiesToEven, applied to the decoded operands, is the pattern that Evidentc.Binary32.add, sub, mul and div return, bit for bit; both return the quiet NaN 0x7FC00000 for every NaN result. Not covered: Evidentc.Binary32.sqrt, trunc, toU32 and ofBits, which have no generic counterpart here, and the operations of Evidentc.Binary32 under another rounding function (addWith and its siblings with an argument other than ofRat)"⟩,
  ⟨"boundary_values", .proven, "BinaryFormat.binary16_boundaries, BinaryFormat.binary32_boundaries, BinaryFormat.binary64_boundaries, BinaryFormat.directed_examples, BinaryFormat.zero_sum_sign, BinaryFormat.convert_examples, BinaryFormat.coarse_examples (decide +kernel)",
    "decided by the kernel: in binary16, binary32 and binary64 the patterns of 1, 1/3 and 0.1, of ties to even at 2^prec + 1, of the largest finite value, of the overflow threshold and the value below it, of the smallest subnormal and of half of it (which rounds to zero with the sign kept); the three directed rounding directions on ±1/3, on an overflow and on an underflow in binary16; the sign of an exact zero sum in each of the four directions; conversions of 1/3 between the three formats; and, in a format with 3 significand bits whose unit is 4 (the three standard formats have a unit below 1), the rounding of 1, 4 and 16, a product, a quotient and the conversions to and from binary16, which fix on which side of a fraction the worth of a unit stands. Statements about these values only"⟩,
  ⟨"negative_controls", .proven, "BinaryFormat.emin_off_by_one, BinaryFormat.binary16_differs_from_binary32, BinaryFormat.encoding_hypotheses_needed, BinaryFormat.directions_differ (decide +kernel)",
    "decided by the kernel: a valid format equal to binary32 except that emin and emax are one larger decodes the subnormal pattern 0x00000001 to one unit of 2^-148, not the 2^-149 of Evidentc.Binary32.units, and multiplies it by the pattern of 2.0 to 0x00000004 where Evidentc.Binary32.mul gives 0x00000002, and binary32 with only emin one larger is not a valid format; 1 + 2^-20 is exact in binary32 and rounds to 1 in binary16, and 65520 is finite in binary32 and overflows in binary16; a NaN pattern with a payload or a sign, a representation that is not canonical and a 33-bit pattern do not come back through the encoding; at the tie 2^24 + 3 the direction towardZero does not give Evidentc.Binary32.ofRat's pattern and nearestEven does"⟩,
  ⟨"ieee_754_reading", .assumed, "IEEE 754-2019 § 3.3 (sets of floating-point data), § 3.4 and § 3.6 (binary interchange format encodings and parameters), § 4.3 (rounding-direction attributes), § 5.4.1 and § 5.4.2 (arithmetic operations, convertFormat), § 6.1 to § 6.3 (infinities, NaNs, the sign bit), § 7.2 to § 7.4 (invalid operation, division by zero, overflow)",
    "the definitions of this package are a reading of the standard: that they are what the standard prescribes is not a theorem. At binary32 with roundTiesToEven they are proven equal to the shared library's model (binary32_operations_agree), which rests on the same reading; at binary64, binary32 and binary16 they are tested against Rust (rust_matches_vectors). Not modelled: the exception flags of § 7 (underflow and inexact included), NaN payloads and signalling NaNs, roundTiesToAway, and every operation other than the five defined"⟩,
  ⟨"rust_float_semantics", .assumed, "the Rust reference (Rust 1.97.1), Floating-point types and Numeric cast; the standard library documentation of f32 and f64 (IEEE 754-2008 binary32 and binary64), f64::from_bits and f64::to_bits",
    "on the platform tested, Rust's +, -, *, / on f64 and f32, its as casts between f32 and f64 and from u64 are the IEEE 754 operations with roundTiesToEven, each rounded once (no extended intermediate precision, no contraction, no fast-math), and a NaN result may have any sign and payload, so the comparison accepts any NaN where the model gives its NaN. Rust offers no control of the rounding direction, so the directed directions of the model are not compared with a target at all"⟩,
  ⟨"binary16_reference", .assumed, "vectors_cpu.rs: half_to_f64 and f64_to_half, written by hand with integer operations on the bits (rustc 1.97.1 rejects the type f16 as unstable, error E0658, which check.sh checks); the argument that rounding twice is harmless is in the README",
    "the binary16 reference computes x op y by widening both operands to f64 exactly, applying the f64 operation and narrowing the result to binary16 with a hand-written round to nearest, ties to even. A sum, difference or product of two binary16 values is exact in f64, so only the narrowing rounds; a quotient is rounded twice, to 53 bits and then to 11, and that this gives the correctly rounded quotient (a quotient of two 11-bit significands is either a binary16 midpoint exactly or further from every midpoint than a 53-bit rounding moves it) is argued in the README and not proven here. The reference is independent of the Lean model only in that it is written separately, in another language, on bits"⟩,
  ⟨"external_sources", .assumed, "the Fortran numeric model (RADIX, DIGITS, MINEXPONENT, MAXEXPONENT) and Flocq, as described in the README; not checked against the sources in this experiment, except the first lines of Flocq's COPYING file",
    "what the README says of sources outside this repository is written from memory and was not checked against them: that the Fortran numeric model has fractions in [1/b, 1) and so MINEXPONENT = -125 and MAXEXPONENT = 128 for binary32; that Flocq's FLT format takes the exponent of the smallest quantum (-149 for binary32), that its IEEE754.Binary has emax = 128 for binary32 and a value type with a boundedness proof, and that it is generic in the radix. Read in this experiment: the head of the file COPYING of Flocq's repository, the GNU Lesser General Public License, version 3. The licenses of Lean core, Batteries and mathlib (Apache-2.0) were read by a reviewer in pinned copies, not by this experiment's checks. No theorem or test depends on any of these statements"⟩,
  ⟨"reference_vectors", .tested, "`generate vectors` (compiled Lean, the definitions of BinaryFormat)",
    s!"{vectorCount} vector lines of {functionCount} functions: add, sub, mul and div at binary16, binary32 and binary64 on every ordered pair of {(edges binary64).length} boundary patterns per format and on {randomPairs} pseudo-random pairs per format; the six conversions between the three formats on the boundary patterns, {randomSingles} pseudo-random patterns each and, for the narrowing ones, the midpoints between neighbours of the narrower format and the patterns next to them; u64 to binary64 and to binary32 on {u64Inputs.length} integers. Values computed from the definitions that the theorems are about; the vectors are not a further proof"⟩,
  ⟨"rust_matches_vectors", .tested, "vectors_cpu.rs (hand-written) with rustc 1.97.1 on x86_64 Linux",
    s!"Rust's f64 and f32 arithmetic and casts, and the binary16 reference of binary16_reference, give the output of every one of the {vectorCount} vector lines (0 mismatched) under bit equality up to NaN, the equality of scripts/f32_results.rs at each width: the same bits where neither is a NaN, and a NaN of any sign and payload counting as the model's NaN; {nanCount} of them are NaN in the model and in Rust: 1528 at binary16, 1441 at binary32 and 1446 at binary64, of which 0, 1082 and 1083 have other bits than the model's NaN, so plain bit equality does not hold at binary32 and binary64 (at binary16 the count is 0 by construction, since the binary16 reference narrows every NaN to 0x7E00, the model's NaN). This tests the assumptions ieee_754_reading, rust_float_semantics and binary16_reference on these inputs, for roundTiesToEven only"⟩,
  ⟨"model_mutants", .tested, "check.sh: `generate vectors-mutant NAME` for each wrong model, through vectors_cpu.rs compiled with rustc 1.97.1 on x86_64 Linux",
    s!"{mutantSetups.length} deliberately wrong models each fail vectors_cpu.rs on the same inputs: the three directed rounding directions in place of roundTiesToEven, and the three formats with emin and emax one too large"⟩,
  ⟨"reference_mutants", .tested, "check.sh: mutated copies of vectors_cpu.rs, each compiled with rustc 1.97.1 on x86_64 Linux and run on the vectors",
    "6 mutated copies each fail on the vectors: the binary16 narrowing with ties away from zero, with truncation, and with the subnormal threshold one binade too low; the binary16 widening with subnormals read as normal values; binary64 division through f32; and u64 to binary64 through i64"⟩,
  ⟨"directed_rounding_on_targets", .unknown, "none: no target here has a rounding direction control",
    "the directed rounding directions are proven properties of the model (generic_rounding) and kernel-decided examples (boundary_values); nothing compares them with hardware or with a library, and Evidentc.Binary32 has no directed rounding to agree with"⟩,
  ⟨"target_fidelity", .unknown, "none",
    "that a target computes a format's semantics is outside this package: nothing here is about WGSL (whose f16 is an optional extension and whose f32 operations are not required to be correctly rounded), about flushing subnormals to zero, about fused or contracted operations, or about the evidentc IR, which is not changed and still refers to Evidentc.Binary32"⟩,
  ⟨"not_covered", .unknown, "none",
    "not proven or not attempted: a radix other than 2 (decimal formats, and a radix parameter as in Flocq and in the Fortran numeric model); monotonicity over signed values as one statement (it follows on paper from round_mono and round_neg); error bounds per operation as theorems; relative error bounds and the standard model fl(x) = x(1 + δ), which experiments/binary32-real proves for binary32 over ℝ with mathlib and which is not generalised here; square root, fused multiply-add, remainder, comparisons, conversions to and from integers and decimal text as operations; exception flags, NaN payloads, signalling NaNs; formats that are not interchange-style (the x87 80-bit format with an explicit leading bit); the replacement of Evidentc.Binary32 by the generic model (the README lists what it would take); existing Lean 4 floating-point formalizations other than Lean core's Float, Batteries and mathlib's Mathlib/Data/FP/Basic.lean were not evaluated, and no lemma of an existing experiment is reused, so the question of reusing rounding and error lemmas is answered only in part: such lemmas can be proven without mathlib, as here"⟩
]

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "binary floating-point arithmetic for every format given by a precision, an exponent range and an exponent field width, with four rounding directions; binary16, binary32 and binary64 as instances; and the agreement of the binary32 instance with Evidentc.Binary32"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] =>
    for l in lines std do IO.println l
    pure 0
  | ["vectors-mutant", name] =>
    match mutantSetups.lookup name with
    | some s =>
      for l in lines s do IO.println l
      pure 0
    | none =>
      IO.eprintln s!"unknown mutant: {name}"
      pure 2
  | ["mutants"] =>
    for (name, _) in mutantSetups do IO.println name
    pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | _ =>
    IO.eprintln "usage: generate (vectors | vectors-mutant NAME | mutants | manifest)"
    pure 2
