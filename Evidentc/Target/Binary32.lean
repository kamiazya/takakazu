import Evidentc.StringEq
import Evident.Numerics.Binary32

/-!
# Binary32 in the compiler: the model's former names, NaN results and decimal literals

The interface `Binary32Ops` and the finite model of IEEE 754 binary32 with
round-to-nearest-even, `Binary32.rne`, with its encoding, rounding, exactness and comparison
and their theorems, are defined in evident, in `Evident.Numerics.Binary32` (namespace
`Evident.Numerics`), and depend on Lean core only. The `f32` parts of the IR (`Evidentc.Ir`)
and of the Rust and WGSL ASTs (`Evidentc.Target.Rust`, `Evidentc.Target.Wgsl`) are given a
semantics over every `Binary32Ops`, so a lowering theorem stated for every instance holds for
whichever one a target implements, provided its operations are functions of their operands.
On NaN results no target is such an instance (see NaN results below), so the theorems carry
over to a target only up to the bits of NaN results. `Binary32.rne` is the instance the IR's
semantics is stated against.

This module keeps the names that these declarations had before they moved to evident
(`Evidentc.Binary32Ops`, its constructor and fields, and `Evidentc.Binary32.*`) as aliases
(`export`) of the declarations in `Evident.Numerics`: each old name resolves to the same
constant, so code that names them, opens `Evidentc.Binary32` or uses the short name
`Binary32.rne` inside the namespace `Evidentc` builds unchanged and proves the same statements.
The aliases are not deprecated: Lean cannot mark an `export` alias as deprecated, and a
deprecated `abbrev` or `theorem` would be a different constant, which `rw` and `simp` do not
match against the moved definitions.

What names the compiler's targets stays here: how a target's NaN results are compared with
the model, which decimal literals every target accepts (`Binary32.literalOk`), and the text of
a decimal literal (`decimalParts`).

## NaN results

The semantic assumption about each target treats a NaN result as a set of values: any NaN, with
its sign and payload unspecified. For rustc, the Rust reference and the standard library leave
the bits of a NaN that an `f32` operation produces non-deterministic, and they can depend on code
generation, not only on the operands: LLVM may exchange the operands of a commutative operation,
and on x86_64 the hardware returns the payload of the first NaN operand, so the same source
expression compiled in two contexts, or in the release and the debug profiles, can give NaNs of
different bits. For WGSL, the specification fixes no bit pattern of a NaN, and under its Finite
Math Assumption (§ 15.7.2) a NaN result may be an indeterminate value (see `Evidentc.Target.Wgsl`
for what that excludes). So the assumption that a target computes `Binary32.rne` reads: on every
input where the model's result is not a NaN, the target's result has the model's bits; where the
model's result is a NaN, the target's result is a NaN of any bits.

A test that compares a target's results with the model, a reference or another function compares
them with bit equality up to NaN: the same bits on results that are not NaN, the sign of zero
included, and two NaNs equal whatever their bits; a NaN and a value that is not a NaN differ, in
either order. Its claim says which equality it used, and how many results were NaN and how many
of those differed in bits; where none did, it may say that plain bit equality held on its inputs.
For the Rust programs of the tests, the equality is defined in `scripts/f32_results.rs`. The
comparisons of the CPU programs (`vectors_cpu.rs`) of posterize-f32, two-sum, vector-length,
exp-f32, float-float, complex-pairs, exact-sum, binary-format, scalar-params (and its
`gather_cpu.rs`), wave-grid, fixed-point and dimensioned-quantities use it (binary-format at
binary32, and the same rule at binary16 and binary64). So do the comparison of `powi` with its
reference in derive-rayleigh (`reference_cpu.rs`), the contract `nan-equal` of the runner of
conformance-harness (`runner/harness.rs`), and the programs of `tests/gpu-conformance` that
compare `f32` results of a WGSL function on the GPU with the Rust function (posterize, exp, length,
rayleigh, two_sum, float_float, scalar_params, wave and storage). Where WGSL leaves more open than
a NaN's bits (the sign of a zero, values outside the domain, the accuracy of a built-in), those GPU
programs accept that on top of this equality and count it apart. Two comparisons do not use it: the
GPU programs exact_sum and conversions, whose `f32` words are assembled from integer operations or
are conversions whose open cases they classify themselves.
The GPU program fixed_point compares `u32` words only and has no `f32` result to compare.
`Binary32.rne` keeps returning the one NaN `0x7FC00000`; the model does not change.
## Decimal literal text

`decimalParts` gives the text of a decimal literal.

This module depends on Lean core and evident only.
-/

namespace Evidentc

export Evident.Numerics (Binary32Ops)

namespace Binary32Ops

export Evident.Numerics.Binary32Ops (mk ofDecimal mul div add sub neg ofU32 sqrt trunc floor toU32
  ofBits exponentField lt)

end Binary32Ops

/-- The text of the decimal `m / 10 ^ e` with exactly `e` digits after the decimal point
and at least one digit before it, as (digits before the point, digits after it). -/
def decimalParts (m e : Nat) : String × String :=
  let ds := toString m
  let ds := "".pushn '0' (e + 1 - ds.length) ++ ds
  ((ds.take (ds.length - e)).toString, (ds.drop (ds.length - e)).toString)

#guard decimalParts 10000 1 = ("1000", "0")
#guard decimalParts 124062 8 = ("0", "00124062")
#guard decimalParts 5 0 = ("5", "")

namespace Binary32

export Evident.Numerics.Binary32 (expField fracField signBit isNaN isInf isFinite isZero units
  infMag signed nan inf zero neg neg_toNat_add neg_expField neg_fracField neg_signBit neg_isNaN
  neg_units neg_neg_self log2Aux log2Aux_eq log2 log2_eq_nat_log2 log2_eq roundMag ofRat Rounding
  exactRat KeepsRepresentable ofRat_keepsRepresentable signedUnits roundSum addWith subWith
  mulWith divWith sqrtAux sqrtAux_spec natSqrt natSqrt_spec ofU32With ofDecimalWith sqrtWith trunc
  floor toU32 isNormal ofBits exponentField lt le add sub mul div ofU32 ofU32_exact_of_lt
  ofDecimal sqrt rne addWith_neg rne_add_neg_mul addExact subExact mulExact divExact ofU32Exact
  ofDecimalExact not_isNaN_of_isFinite not_isInf_of_isFinite lt_of_isNaN_left lt_of_isNaN_right
  lt_zero_zero units_lt_units_inf lt_trans lt_inf_of_isFinite neg_inf_lt_of_isFinite
  le_of_isNaN_left le_of_isNaN_right le_zero_zero le_eq_not_lt isNaN_ofDecimal lt_one_or_zero_lt
  addWith_eq_of_exact subWith_eq_of_exact mulWith_eq_of_exact divWith_eq_of_exact
  ofU32With_eq_of_exact ofDecimalWith_eq_of_exact roundMag_mul_right roundMag_div_eq_mul
  isReciprocal isNormal_parts not_isZero_of_isInf div_eq_mul_of_isReciprocal maxUnits example5
  relErrBelow4u example5_relErr)

/-! ## Literals that every target accepts -/

/-- The decimal literal `m / 10 ^ e` has at most 20 digits in `m` (WGSL § 3.5.2 keeps 20
significant digits) and is at most the largest finite binary32 value, so it neither
overflows nor rounds to infinity in any rounding direction. -/
def literalOk (m e : Nat) : Bool := m < 10 ^ 20 && m * 2 ^ 149 ≤ maxUnits * 10 ^ e

/-! ## Tests -/

#guard literalOk 124062 8 && literalOk 10000 1
#guard literalOk 1 0
#guard literalOk (10 ^ 20) 0 = false
#guard literalOk (2 ^ 128) 0 = false

end Binary32

end Evidentc
