import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The exponent of an `f32` value, read from its bits

`Bits.program` computes `exponent_f32(x)`, the unbiased exponent `E - 127` of `x` as an `f32`
integer, where `E` is the biased exponent field of the bits of `x`. For a positive normal `x` this
is `⌊log₂ x⌋` (`program_eval_exponent`). It reads the bits with the words of the IR
(`Evidentc.Ir.FWord.bitsOf`, `shr`, `shl`), where `Log.program` finds the exponent by seven levels
of comparisons:

* `nx = -x`, the sign bit flipped (exact), so that a positive `x` has the sign bit set;
* `s = bitcast<f32>((bits(nx) >> 23) << 15)`: the word `(256 + E) · 2^15`, whose biased exponent
  field is `1` and whose significand holds `E` in its top 8 bits, the normal number
  `2^-126 · (1 + E/256)` (the bit cast has a value only on normal patterns, and this pattern is
  one whenever the sign bit of `nx` is set);
* `t = (s · 2^63) · 2^63 = 1 + E/256` and the result `t · 256 - 383 = E - 127`, each operation exact.

The IR has no conversion of a word to `f32` (the operand of `FExpr.ofU32` is a `u32` expression of
the `u32` variables), so the word is turned into an `f32` by the bit cast and exact scalings.

Its value over every binary32 interface is `value ops x` (`program_evalWith`), and its Rust and
WGSL ASTs, from the checked lowerings, return that value (`bitsRust_evalF32`, `bitsWgsl_evalF32`).
In `Binary32.rne`, on every bit pattern (`program_eval_of_signBit_false`,
`program_eval_of_signBit_true`):

* a pattern with the sign bit clear gives the `f32` integer `E - 127`, finite: `⌊log₂ x⌋` for a
  normal `x`, `-127` for `+0` and every positive subnormal, `128` for `+∞` and every NaN with the
  sign bit clear;
* a pattern with the sign bit set (a negative value, `-0`, a NaN with the sign bit set) gives no
  value: the word then has the biased exponent field `0`, and the bit cast none.

That a target computes these values assumes that `-x` flips the sign bit, also of a NaN, and that
`x.to_bits()` and `bitcast<u32>(nx)` return the bits of `nx`; on WGSL, § 15.7.2 does not promise
that for a subnormal, a zero, an infinity or a NaN (`Evidentc.Ir.FWord.bitsOf`).

This module depends on Lean core and evidentc only.
-/

namespace F32Transcendentals.Bits

open Evidentc Evidentc.Ir

/-- `2^63`, the scale applied twice. -/
def two63 : FExpr := .lit 9223372036854775808 0

/-- The word `(bits(nx) >> k) << 15`; `k = 23` in the kernel. -/
def word (k : Nat) : FWord := .shl (.shr (.bitsOf "nx") k) 15

/-- The program with the right shift by `k`: the kernel for `k = 23`, a negative control for
another `k`. -/
def programWith (k : Nat) : F32Program where
  params := [("x", .f32)]
  body := []
  decls := [("nx", .neg (.var "x")), ("s", .ofBits (word k)),
    ("t", .mul (.mul (.var "s") two63) two63)]
  result := .sub (.mul (.var "t") (.lit 256 0)) (.lit 383 0)

/-- The kernel: the unbiased exponent of `x`. -/
def program : F32Program := programWith 23

theorem program_checked : program.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The value of `program` over `ops`. -/
def value (x : F) : Option F := do
  let b ← ops.toBits (ops.neg x)
  let s ← ops.ofBits ((b >>> 23) <<< 15)
  let c := ops.ofDecimal 9223372036854775808 0
  pure (ops.sub (ops.mul (ops.mul (ops.mul s c) c) (ops.ofDecimal 256 0)) (ops.ofDecimal 383 0))

theorem program_evalWith (x : F) : program.evalWith ops [.inr x] = value ops x := by
  simp only [program, programWith, F32Program.evalWith, word, two63, value]
  simp [bindParams, execStmts, execFDecls, FExpr.evalWith, FWord.evalWith, List.lookup]
  cases ops.toBits (ops.neg x) with
  | none => rfl
  | some b =>
    simp only [Option.some_bind]
    cases ops.ofBits (b >>> 23 <<< 15) <;> simp [List.lookup]

end Value

/-- The value of the scalings for the biased exponent `E`: `s · 2^63 · 2^63 · 256 - 383`, where
`s` is the pattern `(256 + E) · 2^15`. -/
def scaled (E : Nat) : BitVec 32 :=
  let s : BitVec 32 := BitVec.ofNat 32 ((256 + E) * 2 ^ 15)
  let c := Binary32.rne.ofDecimal 9223372036854775808 0
  Binary32.rne.sub
    (Binary32.rne.mul (Binary32.rne.mul (Binary32.rne.mul s c) c) (Binary32.rne.ofDecimal 256 0))
    (Binary32.rne.ofDecimal 383 0)

/-- Each scaling and the subtraction are exact: for every biased exponent `E`, `scaled E` is the
finite `f32` integer `E - 127`. Decided by the kernel on the 256 values of `E`. -/
theorem scaled_exact : ∀ E, E < 256 →
    Binary32.isFinite (scaled E) = true ∧
      Binary32.signedUnits (scaled E) = ((E : Int) - 127) * 2 ^ 149 := by
  decide +kernel

/-- The word of the kernel for a pattern with the sign bit clear: `(256 + E) · 2^15`. -/
theorem word_of_signBit_false (x : BitVec 32) (h : Binary32.signBit x = false) :
    ((Binary32.neg x) >>> 23) <<< 15 = BitVec.ofNat 32 ((256 + Binary32.expField x) * 2 ^ 15) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [Binary32.signBit, decide_eq_false_iff_not, Nat.not_le] at h
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Binary32.neg_toNat_add,
    BitVec.toNat_ofNat, Binary32.expField, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- On a pattern with the sign bit clear the kernel's value is `scaled E`, the finite `f32`
integer `E - 127` (`scaled_exact`), `E` the biased exponent field of `x`. -/
theorem program_eval_of_signBit_false (x : BitVec 32) (h : Binary32.signBit x = false) :
    program.eval [.inr x] = some (scaled (Binary32.expField x)) := by
  have hE : Binary32.expField x < 256 := by
    simp only [Binary32.expField]; omega
  have hn : Binary32.isNormal (BitVec.ofNat 32 ((256 + Binary32.expField x) * 2 ^ 15)) = true := by
    simp only [Binary32.isNormal, Binary32.expField, BitVec.toNat_ofNat, bne_iff_ne, ne_eq,
      Bool.and_eq_true]
    omega
  rw [F32Program.eval, program_evalWith]
  simp only [value, Binary32.rne, Binary32.toBits, Option.pure_def, Option.bind_eq_bind,
    Option.some_bind]
  rw [word_of_signBit_false x h, Binary32.ofBits, if_pos hn]
  rfl

/-- On a pattern with the sign bit set the kernel has no value: the word has the biased exponent
field `0`, which the bit cast does not read. -/
theorem program_eval_of_signBit_true (x : BitVec 32) (h : Binary32.signBit x = true) :
    program.eval [.inr x] = none := by
  have hx := x.isLt
  simp only [Binary32.signBit, decide_eq_true_eq] at h
  have hw : Binary32.isNormal (((Binary32.neg x) >>> 23) <<< 15) = false := by
    simp only [Binary32.isNormal, Binary32.expField, BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight, Binary32.neg_toNat_add, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have h0 : (x.toNat + 2 ^ 31) % 2 ^ 32 / 2 ^ 23 * 2 ^ 15 % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 := by omega
    simp [h0]
  rw [F32Program.eval, program_evalWith]
  simp only [value, Binary32.rne, Binary32.toBits, Option.pure_def, Option.bind_eq_bind,
    Option.some_bind]
  rw [Binary32.ofBits, if_neg (by simp [hw])]
  rfl

/-- **The exponent of a positive normal value.** For every normal `x` with the sign bit clear,
the kernel returns a finite `z` that is the integer `E - 127` (in units of `2^-149`), and
`2^(E - 127) ≤ x < 2^(E - 126)` (in the same units), so `z = ⌊log₂ x⌋`. -/
theorem program_eval_exponent (x : BitVec 32) (hs : Binary32.signBit x = false)
    (hn : Binary32.isNormal x = true) :
    ∃ z, program.eval [.inr x] = some z ∧ Binary32.isFinite z = true ∧
      Binary32.signedUnits z = ((Binary32.expField x : Int) - 127) * 2 ^ 149 ∧
      2 ^ 23 * 2 ^ (Binary32.expField x - 1) ≤ Binary32.units x ∧
      Binary32.units x < 2 ^ 24 * 2 ^ (Binary32.expField x - 1) := by
  have hE : Binary32.expField x < 256 := by
    have hx := x.isLt
    simp only [Binary32.expField]; omega
  obtain ⟨hf, hu⟩ := scaled_exact _ hE
  refine ⟨_, program_eval_of_signBit_false x hs, hf, hu, ?_, ?_⟩
  all_goals
    simp only [Binary32.isNormal, bne_iff_ne, ne_eq, Bool.and_eq_true] at hn
    have hT : Binary32.fracField x < 2 ^ 23 := by simp only [Binary32.fracField]; omega
    simp only [Binary32.units, if_neg hn.1]
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

/-! ## Rust and WGSL -/

/-- The name of the emitted function. -/
def name : String := "exponent_f32"

def bitsRust : Rust.F32FnDef := program.toRust name
def bitsWgsl : Wgsl.F32FnDef := program.toWgsl name

theorem program_toRust? : program.toRust? name = .ok bitsRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos program_checked]; rfl

theorem program_toWgsl? : program.toWgsl? name = .ok bitsWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos program_checked]; rfl

/-- The Rust AST of `exponent_f32` returns the kernel's value over every binary32 interface. -/
theorem bitsRust_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    bitsRust.evalF32 ops [.inr x] = value ops x := by
  rw [Ir.F32Program.toRust?_eval ops name program bitsRust program_toRust?, program_evalWith]

/-- The WGSL AST of `exponent_f32` returns the kernel's value over every binary32 interface. -/
theorem bitsWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) :
    bitsWgsl.evalF32 ops [.inr x] = value ops x := by
  rw [Ir.F32Program.toWgsl?_eval ops name program bitsWgsl program_toWgsl?, program_evalWith]

/-- No `+`, `-` or `*` of the WGSL AST is a const-expression. -/
theorem bitsWgsl_noConstArith : bitsWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith name bitsWgsl program_toWgsl?

/-- Negative control of check.sh: the right shift by 24 in place of 23. -/
def mutantShift : F32Program := programWith 24

theorem mutantShift_checked : mutantShift.checked = true := by decide

-- `1` gives `+0`, `2` gives `1`, `0.75` gives `-1`, `2^-126` gives `-126`, the largest finite
-- value gives `127`; `+0` and the smallest subnormal give `-127`, `+∞` and a NaN give `128`;
-- `-1`, `-0` and a NaN with the sign bit set give no value.
#guard program.eval [.inr 0x3F800000] = some 0x00000000
#guard program.eval [.inr 0x40000000] = some 0x3F800000
#guard program.eval [.inr 0x3F400000] = some 0xBF800000
#guard program.eval [.inr 0x00800000] = some 0xC2FC0000
#guard program.eval [.inr 0x7F7FFFFF] = some 0x42FE0000
#guard program.eval [.inr 0x00000000] = some 0xC2FE0000
#guard program.eval [.inr 0x00000001] = some 0xC2FE0000
#guard program.eval [.inr 0x7F800000] = some 0x43000000
#guard program.eval [.inr 0x7FC00000] = some 0x43000000
#guard program.eval [.inr 0xBF800000] = none
#guard program.eval [.inr 0x80000000] = none
#guard program.eval [.inr 0xFFC00000] = none
#guard mutantShift.eval [.inr 0x40000000] ≠ some 0x3F800000

end F32Transcendentals.Bits
