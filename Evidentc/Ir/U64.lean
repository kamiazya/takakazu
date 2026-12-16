import Evidentc.Ir.Rewrite
import Evidentc.Target.Cost

/-!
# `u64` values as pairs of `u32` words

The IR has no 64-bit type. A `u64` value is written as two `u32` words, its upper half `hi`
and its lower half `lo`, and denotes the `BitVec 64` value `hi ++ lo` (`BitVec.append`). This
module gives the operations on such pairs as IR expressions (`Pair`, a pair of `Expr`), each
proven to compute the `BitVec 64` operation on every input (`Pair.eval_add`, `Pair.eval_mul`,
...), and, below them, the identities over `BitVec 32` that they rest on (`add_append`,
`mul_append`, `ushiftRight_append_of_lt`, ...).

## Why a pattern over `u32`, not a type of the IR

`u64` is a modelling pattern: a program keeps each `u64` value in two `u32` variables, and
computes with the expressions of `Pair`. The IR, its semantics (`BitVec 32`), its checks and
its two lowerings stay as they are, and so do the lowering theorems: a program written with
`Pair` is an `Ir.Program` or `Ir.ArrayProgram` like any other, so `Program.toRust?_eval`,
`Program.toWgsl?_eval` and their `ArrayProgram` forms are the proof that the Rust and the WGSL
functions return what the program returns. What a `u64` model needs proven is only that the
pair expressions compute the `BitVec 64` operations, which is this module.

The alternative, a `u64` type of the IR lowered to native `u64` in Rust and to `u32` pairs in
WGSL, was not taken, for these reasons:

* WGSL has no 64-bit integer type, so a lowering to pairs and its proof are needed anyway. As a
  type of the IR, that lowering would be a new pass with its own proof over the environments of
  the IR (fresh names for the halves, a carry and the partial products of a product), where here
  it is a set of expressions whose proofs are about values only.
* With native `u64` in Rust, the CPU and the GPU would compute through different operations
  (one `wrapping_mul` against about thirty `u32` operations for a product: 9 products, 7
  additions and 17 shifts as written, and 7 products once `Ir.ArrayProgram.rewrite` computes
  repeated subexpressions once, as in SplitMix64's `cost.json`), so a comparison of the two would
  compare two lowerings, each with its own proof and its own target semantics: a Rust AST with
  `u64` values, its printer and its cost would all be new. With pairs in both targets, the two
  functions are printed from the same program, and the existing lowering proofs cover both.
* What a pair costs is visible: the static cost (`Evidentc.Cost`) of a generated function
  counts its `u32` operations. A product of two pairs needs 7 distinct `u32` products: 4 of
  16-bit halves for the upper word of the product of the lower halves, and 3 more; the
  expression tree computes two of the 4 twice, so it has 9, and 7 after the rewrite
  `Ir.ArrayProgram.rewrite` (see "Shared partial products" below). Rust would do it with one `u64`
  multiplication. Where that cost matters, `Evidentc.Ir.U64Native` adds a native Rust path as a
  lowering option of a pair program, with its own proof, without changing what a model means.

## Operations

For pairs `a` and `b` (`hi ++ lo`):

* `a.xor b`: the xor of the halves (`BitVec.xor_append` of Lean core).
* `a.add b`: wrapping `+` modulo `2^64`: `lo = a.lo + b.lo`, and the carry, `1` if `lo < a.lo`
  (as unsigned integers) and `0` otherwise, written with `select`, is added to the upper sum
  (`add_append`).
* `a.mul b`: wrapping `*` modulo `2^64`: `lo = a.lo * b.lo`, and
  `hi = mulHi a.lo b.lo + a.hi * b.lo + a.lo * b.hi` (`mul_append`), where `mulHi x y`, the
  upper word of the 64-bit product of two `u32` words, is built from the four products of their
  16-bit halves, since WGSL has no 32 × 32 → 64 multiplication: each such product is below
  `2^32` and does not wrap (`toNat_mulHi`). A literal operand (`Pair.lit`) has literal halves,
  so a product by a constant needs no masking of the constant (`lo16Expr`, `hi16Expr`).
* `a.shr k` and `a.shl k`: logical shifts by a constant `k`. Below 32 the two halves exchange
  `k` bits, combined with `^`, which is `|` here since the bits do not overlap
  (`ushiftRight_append_of_lt`, `shiftLeft_append_of_lt`); from 32 to 63 one half moves to the
  other and the other becomes `0` (`ushiftRight_append_of_ge`, `shiftLeft_append_of_ge`); from
  64 both are `0`.
* `a.hi`, `a.lo`: the halves (`Pair.eval_hi`, `Pair.eval_lo`, through `hi_append`,
  `lo_append` and `hi_append_lo`).

The theorems hold in every environment, for every value of the operands. Those of `^`, `+` and
`*` have no condition (`Pair.eval_xor`, `Pair.eval_add`, `Pair.eval_mul`): where an operand has
no value, the result has none. Those of the shifts (`Pair.eval_shr`, `Pair.eval_shl`) assume
that the operand has a value and that `k < 64`: a shift by 32 or more does not read the half
that it shifts out.

## What the IR checks still decide

A program built from pairs is checked by `Program.checked` or `ArrayProgram.checked` like any
other, and the lowerings refuse it when the check fails. The pair expressions keep the rules of
the check when their operands are variables or, for the right operand of `add` and `mul`,
literals: every shift is by less than 32 (`shr` and `shl` choose the form by `k`), and every
shift, `+` and `*` has a left operand that reads a variable. An expression with a literal as
the left operand of `+`, `*` or a shift (for example the upper half `0` of `a.shr 40` as the
left operand of `add`) is not checked; such a program is refused, not lowered differently.
Expressions are trees: an operand that occurs twice is computed twice. A program declares the
halves of intermediate values as variables (`Pair.decl`) to compute them once, and the rewrite
`Ir.ArrayProgram.rewrite` computes the other repeated subexpressions once.

Searched before defining: Lean core v4.19.0 (`Init/Data/BitVec/Lemmas.lean`,
`Init/Data/Nat/Bitwise`) has `BitVec.append`, `BitVec.toNat_append`, `BitVec.xor_append`,
`BitVec.extractLsb'`, `BitVec.setWidth`, `BitVec.toNat_add`, `BitVec.toNat_mul` and
`Nat.two_pow_add_eq_or_of_lt`, used below, but no lemma for `+`, `*` or a shift of an append
(`BitVec.append_add_append_eq_append` is about operands with no common bits), nor an upper half
of a product; these are proven here. No proof here uses `bv_decide`, so none trusts the
compiler (`Lean.ofReduceBool`).

This module depends on Lean core only.
-/

namespace Evidentc.Ir.U64

/-! ## Halves of a `BitVec 64` -/

/-- The upper 32 bits. -/
def hi (x : BitVec 64) : BitVec 32 := x.extractLsb' 32 32

/-- The lower 32 bits. -/
def lo (x : BitVec 64) : BitVec 32 := x.setWidth 32

theorem toNat_append' (h l : BitVec 32) : (h ++ l).toNat = h.toNat * 2 ^ 32 + l.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.two_pow_add_eq_or_of_lt l.isLt]

theorem hi_append (h l : BitVec 32) : hi (h ++ l) = h := by
  apply BitVec.eq_of_toNat_eq
  rw [hi, BitVec.extractLsb'_toNat, toNat_append']
  have := l.isLt; have := h.isLt
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem lo_append (h l : BitVec 32) : lo (h ++ l) = l := by
  apply BitVec.eq_of_toNat_eq
  rw [lo, BitVec.toNat_setWidth, toNat_append']
  have := l.isLt
  omega

theorem hi_append_lo (x : BitVec 64) : hi x ++ lo x = x := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_append', hi, lo, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-! ## Wrapping `+` -/

/-- `1` if the sum `l₁ + l₂` of two lower halves wraps, that is, is below `l₁`; else `0`. -/
def carry (l₁ l₂ : BitVec 32) : BitVec 32 := if (l₁ + l₂).ult l₁ then 1 else 0

/-- The sum modulo `2^64`, half by half: the lower halves add modulo `2^32`, and their carry
goes into the upper sum. -/
theorem add_append (h₁ l₁ h₂ l₂ : BitVec 32) :
    (h₁ ++ l₁) + (h₂ ++ l₂) = (h₁ + h₂ + carry l₁ l₂) ++ (l₁ + l₂) := by
  apply BitVec.eq_of_toNat_eq
  have := l₁.isLt; have := l₂.isLt; have := h₁.isLt; have := h₂.isLt
  rw [BitVec.toNat_add, toNat_append', toNat_append', toNat_append', BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_add, carry]
  by_cases hc : (l₁ + l₂).ult l₁
  · rw [if_pos hc]
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add] at hc
    have : (1 : BitVec 32).toNat = 1 := rfl
    have : (0 : BitVec 32).toNat = 0 := rfl
    omega
  · rw [if_neg hc]
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add] at hc
    have : (1 : BitVec 32).toNat = 1 := rfl
    have : (0 : BitVec 32).toNat = 0 := rfl
    omega

/-! ## Wrapping `*` -/

/-- The lower 16 bits of a word, written with shifts as the IR masks: `(x << 16) >> 16`. -/
def lo16 (x : BitVec 32) : BitVec 32 := (x <<< 16) >>> 16

/-- The upper 16 bits of a word, shifted down: `x >> 16`. -/
def hi16 (x : BitVec 32) : BitVec 32 := x >>> 16

theorem toNat_lo16 (x : BitVec 32) : (lo16 x).toNat = x.toNat % 2 ^ 16 := by
  rw [lo16, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem toNat_hi16 (x : BitVec 32) : (hi16 x).toNat = x.toNat / 2 ^ 16 := by
  rw [hi16, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The upper word of the 64-bit product of two words, from the four products of their 16-bit
halves, none of which wraps (each is below `2^32`), and the sum `mid` of the middle bits, which
is below `3 · 2^16` (`toNat_mulHi`). -/
def mulHi (x y : BitVec 32) : BitVec 32 :=
  let p00 := lo16 x * lo16 y
  let p01 := lo16 x * hi16 y
  let p10 := hi16 x * lo16 y
  let p11 := hi16 x * hi16 y
  let mid := (p00 >>> 16) + lo16 p01 + lo16 p10
  p11 + (p01 >>> 16) + (p10 >>> 16) + (mid >>> 16)

/-- A product of two numbers below `2^16`, as a `u32` product, does not wrap. -/
theorem toNat_mul_of_lt {a b : BitVec 32} (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul]
  have := Nat.mul_lt_mul_of_lt_of_lt ha hb
  omega

/-- The division in `toNat_mulHi`, over `Nat`: the upper word of a sum of the four partial
products, from their 16-bit halves. -/
theorem div_two_pow_32 (q00 q01 q10 q11 : Nat) :
    (q11 * 2 ^ 32 + (q01 + q10) * 2 ^ 16 + q00) / 2 ^ 32 =
      q11 + q01 / 2 ^ 16 + q10 / 2 ^ 16 + (q00 / 2 ^ 16 + q01 % 2 ^ 16 + q10 % 2 ^ 16) / 2 ^ 16 := by
  have h0 := Nat.div_add_mod q00 (2 ^ 16)
  have h1 := Nat.div_add_mod q01 (2 ^ 16)
  have h2 := Nat.div_add_mod q10 (2 ^ 16)
  have m0 := Nat.mod_lt q00 (show 2 ^ 16 > 0 by decide)
  have m1 := Nat.mod_lt q01 (show 2 ^ 16 > 0 by decide)
  have m2 := Nat.mod_lt q10 (show 2 ^ 16 > 0 by decide)
  generalize q00 / 2 ^ 16 = d0 at *
  generalize q01 / 2 ^ 16 = d1 at *
  generalize q10 / 2 ^ 16 = d2 at *
  generalize q00 % 2 ^ 16 = r0 at *
  generalize q01 % 2 ^ 16 = r1 at *
  generalize q10 % 2 ^ 16 = r2 at *
  subst h0 h1 h2
  simp only [Nat.reducePow] at *
  omega

/-- `mulHi x y` is the upper word of the product: `⌊x · y / 2^32⌋`. -/
theorem toNat_mulHi (x y : BitVec 32) : (mulHi x y).toNat = x.toNat * y.toNat / 2 ^ 32 := by
  have l0 : (lo16 x).toNat < 2 ^ 16 := by rw [toNat_lo16]; omega
  have l1 : (hi16 x).toNat < 2 ^ 16 := by have := x.isLt; rw [toNat_hi16]; omega
  have r0 : (lo16 y).toNat < 2 ^ 16 := by rw [toNat_lo16]; omega
  have r1 : (hi16 y).toNat < 2 ^ 16 := by have := y.isLt; rw [toNat_hi16]; omega
  -- The four partial products do not wrap.
  have e00 := toNat_mul_of_lt l0 r0
  have e01 := toNat_mul_of_lt l0 r1
  have e10 := toNat_mul_of_lt l1 r0
  have e11 := toNat_mul_of_lt l1 r1
  have ex : x.toNat = 2 ^ 16 * (hi16 x).toNat + (lo16 x).toNat := by
    rw [toNat_lo16, toNat_hi16]; omega
  have ey : y.toNat = 2 ^ 16 * (hi16 y).toNat + (lo16 y).toNat := by
    rw [toNat_lo16, toNat_hi16]; omega
  simp only [mulHi, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [toNat_lo16 (lo16 x * hi16 y), toNat_lo16 (hi16 x * lo16 y), e00, e01, e10, e11, ex, ey]
  generalize (lo16 x).toNat = a0 at *
  generalize (hi16 x).toNat = a1 at *
  generalize (lo16 y).toNat = b0 at *
  generalize (hi16 y).toNat = b1 at *
  -- x · y in terms of the four products.
  have hxy : (2 ^ 16 * a1 + a0) * (2 ^ 16 * b1 + b0) =
      a1 * b1 * 2 ^ 32 + (a0 * b1 + a1 * b0) * 2 ^ 16 + a0 * b0 := by
    have e32 : (2 : Nat) ^ 32 = 2 ^ 16 * 2 ^ 16 := by decide
    rw [e32, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have p1 : 2 ^ 16 * a1 * (2 ^ 16 * b1) = a1 * b1 * (2 ^ 16 * 2 ^ 16) := by ac_rfl
    have p2 : 2 ^ 16 * a1 * b0 = a1 * b0 * 2 ^ 16 := by ac_rfl
    have p3 : a0 * (2 ^ 16 * b1) = a0 * b1 * 2 ^ 16 := by ac_rfl
    rw [p1, p2, p3]
    omega
  rw [hxy]
  have b00 := Nat.mul_lt_mul_of_lt_of_lt l0 r0
  have b01 := Nat.mul_lt_mul_of_lt_of_lt l0 r1
  have b10 := Nat.mul_lt_mul_of_lt_of_lt l1 r0
  have b11 := Nat.mul_lt_mul_of_lt_of_lt l1 r1
  generalize a0 * b0 = q00 at *
  generalize a0 * b1 = q01 at *
  generalize a1 * b0 = q10 at *
  generalize a1 * b1 = q11 at *
  have key := div_two_pow_32 q00 q01 q10 q11
  have bq : q11 * 2 ^ 32 + (q01 + q10) * 2 ^ 16 + q00 < 2 ^ 64 := by
    rw [← hxy]
    have := Nat.mul_lt_mul_of_lt_of_lt (show 2 ^ 16 * a1 + a0 < 2 ^ 32 by omega)
      (show 2 ^ 16 * b1 + b0 < 2 ^ 32 by omega)
    exact this
  simp only [Nat.reducePow] at *
  omega

/-- The product modulo `2^64`, from `u32` operations: the lower word of the product of the
lower halves, and its upper word `mulHi` plus the two cross products modulo `2^32` (the product
of the upper halves is a multiple of `2^64`). -/
theorem mul_append (h₁ l₁ h₂ l₂ : BitVec 32) :
    (h₁ ++ l₁) * (h₂ ++ l₂) = (mulHi l₁ l₂ + h₁ * l₂ + l₁ * h₂) ++ (l₁ * l₂) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_append', toNat_append', toNat_append', BitVec.toNat_add,
    BitVec.toNat_add, toNat_mulHi, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul]
  have e1 : h₁.toNat * 2 ^ 32 * (h₂.toNat * 2 ^ 32) = (h₁.toNat * h₂.toNat) * 2 ^ 64 := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 32), Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc]
  have e2 : h₁.toNat * 2 ^ 32 * l₂.toNat = (h₁.toNat * l₂.toNat) * 2 ^ 32 := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 32), ← Nat.mul_assoc]
  have e3 : l₁.toNat * (h₂.toNat * 2 ^ 32) = (l₁.toNat * h₂.toNat) * 2 ^ 32 := by
    rw [← Nat.mul_assoc]
  simp only [Nat.add_mul, Nat.mul_add, e1, e2, e3]
  omega

/-! ## Shifts by a constant -/

/-- A logical right shift by `0 < k < 32`: the upper half shifts, and its lowest `k` bits move
into the top of the lower half. The two parts of the lower half have no common bit, so `^` is
their `|`. -/
theorem ushiftRight_append_of_lt (h l : BitVec 32) {k : Nat} (hk : k < 32) :
    (h ++ l) >>> k = (h >>> k) ++ ((l >>> k) ^^^ (h <<< (32 - k))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < 32
  · simp only [h1, if_true]
    by_cases h2 : k + i < 32
    · simp only [h2, if_true]
      have : i < 32 - k := by omega
      simp [this]
    · simp only [h2, if_false]
      have : ¬ i < 32 - k := by omega
      have h3 : i - (32 - k) = k + i - 32 := by omega
      simp [this, h1, h3, BitVec.getLsbD_of_ge l (k + i) (by omega)]
  · simp only [h1, if_false]
    have : ¬ k + i < 32 := by omega
    simp only [this, if_false]
    have h3 : k + i - 32 = k + (i - 32) := by omega
    rw [h3]

/-- A logical right shift by `32 ≤ k`: the upper half shifted by `k - 32` becomes the lower
half, and the upper half is `0`. -/
theorem ushiftRight_append_of_ge (h l : BitVec 32) {k : Nat} (hk : 32 ≤ k) :
    (h ++ l) >>> k = 0#32 ++ (h >>> (k - 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_zero]
  by_cases h1 : i < 32
  · have : ¬ k + i < 32 := by omega
    have h3 : k + i - 32 = k - 32 + i := by omega
    simp [this, h1, h3]
  · have : ¬ k + i < 32 := by omega
    simp only [this, h1, if_false]
    exact BitVec.getLsbD_of_ge h _ (by omega)

/-- A left shift by `0 < k < 32`: the lower half shifts, and its highest `k` bits move into the
bottom of the upper half; `^` is `|` here. -/
theorem shiftLeft_append_of_lt (h l : BitVec 32) {k : Nat} (hk0 : 0 < k) (hk : k < 32) :
    (h ++ l) <<< k = ((h <<< k) ^^^ (l >>> (32 - k))) ++ (l <<< k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight]
  by_cases h1 : i < 32
  · simp only [h1, if_true]
    by_cases h2 : i < k
    · simp [h2]
    · have h3 : i - k < 32 := by omega
      simp [h2, h3, hi]
  · simp only [h1, if_false]
    by_cases h2 : i < k
    · omega
    · have h4 : i - k < 32 ↔ i - 32 < k := by omega
      by_cases h5 : i - 32 < k
      · have h6 : i - k < 32 := by omega
        have h7 : 32 - k + (i - 32) = i - k := by omega
        simp [h2, h5, h6, h7, show i - 32 < 32 by omega, show i < 64 by omega]
      · have h6 : ¬ i - k < 32 := by omega
        have h7 : i - k - 32 = i - 32 - k := by omega
        simp [h2, h5, h6, h7, BitVec.getLsbD_of_ge l (32 - k + (i - 32)) (by omega),
          show i - 32 < 32 by omega, show i < 64 by omega]

/-- A left shift by `32 ≤ k`: the lower half shifted by `k - 32` becomes the upper half, and the
lower half is `0`. -/
theorem shiftLeft_append_of_ge (h l : BitVec 32) {k : Nat} (hk : 32 ≤ k) :
    (h ++ l) <<< k = (l <<< (k - 32)) ++ 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_zero]
  by_cases h1 : i < 32
  · simp [h1, show i < k by omega]
  · by_cases h2 : i < k
    · simp [h1, h2, show i - 32 < k - 32 by omega]
    · have h3 : i - k < 32 := by omega
      have h4 : i - k = i - 32 - (k - 32) := by omega
      simp [h1, h2, h3, h4, show ¬ i - 32 < k - 32 by omega, show i - 32 < 32 by omega,
        show i < 64 by omega, show i - 32 - (k - 32) < 32 by omega]

/-! ## Pairs of IR expressions -/

/-- A `u64` value as two `u32` expressions, its upper and lower halves. -/
structure Pair where
  hi : Expr
  lo : Expr
  deriving Repr, DecidableEq

/-- The `BitVec 64` value of a pair: `hi ++ lo`, where both halves have a value. -/
def Pair.eval (env : Env) (p : Pair) : Option (BitVec 64) := do
  let h ← p.hi.eval env
  let l ← p.lo.eval env
  pure (h ++ l)

/-- The halves `n_hi` and `n_lo` of the `u64` variable `n`. -/
def Pair.var (n : String) : Pair := ⟨.var (n ++ "_hi"), .var (n ++ "_lo")⟩

/-- A 64-bit literal, as two 32-bit literals. -/
def Pair.lit (c : BitVec 64) : Pair := ⟨.lit (U64.hi c), .lit (U64.lo c)⟩

/-- Declare the `u64` variable `n`: `n_hi`, then `n_lo`. The lower half is evaluated after the
declaration of `n_hi`, so its value is that of the pair only where it does not read `n_hi`
(`execStmts_pairDecl` takes this as a condition, which a concrete program shows by `decide`).
A checked program declares no name twice and reads only names in scope, so before this
declaration no `n_hi` is in scope for `p.lo` to read. -/
def Pair.decl (n : String) (p : Pair) : List Stmt := [.decl (n ++ "_hi") p.hi, .decl (n ++ "_lo") p.lo]

/-- `a ^ b`. -/
def Pair.xor (a b : Pair) : Pair := ⟨.xor a.hi b.hi, .xor a.lo b.lo⟩

/-- `1` if `l₁ + l₂` wraps, that is, is below `l₁`, as unsigned integers; else `0` (`carry`). -/
def carryExpr (l₁ l₂ : Expr) : Expr := .select .lt (.add l₁ l₂) l₁ (.lit 1) (.lit 0)

/-- `a + b` modulo `2^64` (`add_append`). -/
def Pair.add (a b : Pair) : Pair :=
  ⟨.add (.add a.hi b.hi) (carryExpr a.lo b.lo), .add a.lo b.lo⟩

/-- The lower 16 bits, `(e << 16) >> 16`; of a literal, the literal of its lower 16 bits. -/
def lo16Expr : Expr → Expr
  | .lit v => .lit (U64.lo16 v)
  | e => .shr (.shl e 16) 16

/-- The upper 16 bits shifted down, `e >> 16`; of a literal, the literal of that value. -/
def hi16Expr : Expr → Expr
  | .lit v => .lit (U64.hi16 v)
  | e => .shr e 16

/-- The upper word of the 64-bit product of two `u32` expressions (`mulHi`), from the products
of their 16-bit halves. -/
def mulHiExpr (x y : Expr) : Expr :=
  let p00 := Expr.mul (lo16Expr x) (lo16Expr y)
  let p01 := Expr.mul (lo16Expr x) (hi16Expr y)
  let p10 := Expr.mul (hi16Expr x) (lo16Expr y)
  let p11 := Expr.mul (hi16Expr x) (hi16Expr y)
  let mid := Expr.add (.add (.shr p00 16) (lo16Expr p01)) (lo16Expr p10)
  .add (.add (.add p11 (.shr p01 16)) (.shr p10 16)) (.shr mid 16)

/-- `a * b` modulo `2^64` (`mul_append`). -/
def Pair.mul (a b : Pair) : Pair :=
  ⟨.add (.add (mulHiExpr a.lo b.lo) (.mul a.hi b.lo)) (.mul a.lo b.hi), .mul a.lo b.lo⟩

/-- `a >> k`, the logical right shift by a constant `k < 64` (`ushiftRight_append_of_lt`,
`ushiftRight_append_of_ge`). Every shift of the result is by less than 32; `k = 0` is `a`,
and `k = 32` moves the upper half without a shift. For `k ≥ 64` the result is `0` (two
literals), which `Pair.eval_shr` does not cover. -/
def Pair.shr (a : Pair) (k : Nat) : Pair :=
  if k = 0 then a
  else if k < 32 then ⟨.shr a.hi k, .xor (.shr a.lo k) (.shl a.hi (32 - k))⟩
  else if k = 32 then ⟨.lit 0, a.hi⟩
  else if k < 64 then ⟨.lit 0, .shr a.hi (k - 32)⟩
  else ⟨.lit 0, .lit 0⟩

/-- `a << k`, the left shift by a constant `k < 64` (`shiftLeft_append_of_lt`,
`shiftLeft_append_of_ge`); as `Pair.shr`, with the halves exchanged. -/
def Pair.shl (a : Pair) (k : Nat) : Pair :=
  if k = 0 then a
  else if k < 32 then ⟨.xor (.shl a.hi k) (.shr a.lo (32 - k)), .shl a.lo k⟩
  else if k = 32 then ⟨a.lo, .lit 0⟩
  else if k < 64 then ⟨.shl a.lo (k - 32), .lit 0⟩
  else ⟨.lit 0, .lit 0⟩

/-! ## The pairs compute the `BitVec 64` operations -/

theorem Pair.eval_lit (env : Env) (c : BitVec 64) : (Pair.lit c).eval env = some c := by
  simp only [Pair.eval, Pair.lit, Expr.eval]
  show some (U64.hi c ++ U64.lo c) = some c
  rw [hi_append_lo]

/-- The upper half of a pair is the upper half of its value. -/
theorem Pair.eval_hi {env : Env} {p : Pair} {x : BitVec 64} (h : p.eval env = some x) :
    p.hi.eval env = some (U64.hi x) := by
  simp only [Pair.eval] at h
  cases hh : p.hi.eval env <;> cases hl : p.lo.eval env <;> simp_all [hi_append]
  · rw [← h, hi_append]

/-- The lower half of a pair is the lower half of its value. -/
theorem Pair.eval_lo {env : Env} {p : Pair} {x : BitVec 64} (h : p.eval env = some x) :
    p.lo.eval env = some (U64.lo x) := by
  simp only [Pair.eval] at h
  cases hh : p.hi.eval env <;> cases hl : p.lo.eval env <;> simp_all [lo_append]
  · rw [← h, lo_append]

theorem Pair.eval_xor (env : Env) (a b : Pair) :
    (a.xor b).eval env = (do let x ← a.eval env; let y ← b.eval env; pure (x ^^^ y)) := by
  simp only [Pair.eval, Pair.xor, Expr.eval]
  cases a.hi.eval env <;> cases a.lo.eval env <;> cases b.hi.eval env <;>
    cases b.lo.eval env <;> simp
  exact BitVec.xor_append.symm

theorem Pair.eval_add (env : Env) (a b : Pair) :
    (a.add b).eval env = (do let x ← a.eval env; let y ← b.eval env; pure (x + y)) := by
  simp only [Pair.eval, Pair.add, carryExpr, Expr.eval]
  cases a.hi.eval env <;> cases a.lo.eval env <;> cases b.hi.eval env <;>
    cases b.lo.eval env <;> simp [add_append, carry, CmpOp.apply] <;> rfl

theorem eval_lo16Expr (env : Env) (e : Expr) :
    (lo16Expr e).eval env = (e.eval env).map U64.lo16 := by
  unfold lo16Expr
  split
  · rfl
  · simp only [Expr.eval]
    cases e.eval env <;> rfl

theorem eval_hi16Expr (env : Env) (e : Expr) :
    (hi16Expr e).eval env = (e.eval env).map U64.hi16 := by
  unfold hi16Expr
  split
  · rfl
  · simp only [Expr.eval]
    cases e.eval env <;> rfl

theorem eval_mulHiExpr (env : Env) (x y : Expr) :
    (mulHiExpr x y).eval env = (do let a ← x.eval env; let b ← y.eval env; pure (mulHi a b)) := by
  simp only [mulHiExpr, Expr.eval, eval_lo16Expr, eval_hi16Expr]
  cases x.eval env <;> cases y.eval env <;> rfl

theorem Pair.eval_mul (env : Env) (a b : Pair) :
    (a.mul b).eval env = (do let x ← a.eval env; let y ← b.eval env; pure (x * y)) := by
  simp only [Pair.eval, Pair.mul, Expr.eval, eval_mulHiExpr]
  cases a.hi.eval env <;> cases a.lo.eval env <;> cases b.hi.eval env <;>
    cases b.lo.eval env <;> simp [mul_append]

/-- A shift reads only the halves it needs: from `32` on, the result does not read the half
that is shifted out, so the theorem assumes that the operand has a value. -/
theorem Pair.eval_shr {env : Env} {a : Pair} {x : BitVec 64} (h : a.eval env = some x) {k : Nat}
    (hk : k < 64) : (a.shr k).eval env = some (x >>> k) := by
  have hh := Pair.eval_hi h
  have hl := Pair.eval_lo h
  rw [← hi_append_lo x]
  unfold Pair.shr
  by_cases h0 : k = 0
  · subst h0
    simp [Pair.eval, hh, hl, BitVec.ushiftRight_zero]
  by_cases h1 : k < 32
  · simp [h0, h1, Pair.eval, Expr.eval, hh, hl, ushiftRight_append_of_lt _ _ h1]
  by_cases h2 : k = 32
  · subst h2
    simp [Pair.eval, Expr.eval, hh, ushiftRight_append_of_ge _ _ (Nat.le_refl 32)]
  · simp [h0, h1, h2, hk, Pair.eval, Expr.eval, hh,
      ushiftRight_append_of_ge _ _ (show 32 ≤ k by omega)]

/-- As `Pair.eval_shr`, for the left shift. -/
theorem Pair.eval_shl {env : Env} {a : Pair} {x : BitVec 64} (h : a.eval env = some x) {k : Nat}
    (hk : k < 64) : (a.shl k).eval env = some (x <<< k) := by
  have hh := Pair.eval_hi h
  have hl := Pair.eval_lo h
  rw [← hi_append_lo x]
  unfold Pair.shl
  by_cases h0 : k = 0
  · subst h0
    simp [Pair.eval, hh, hl, BitVec.shiftLeft_zero]
  by_cases h1 : k < 32
  · simp [h0, h1, Pair.eval, Expr.eval, hh, hl,
      shiftLeft_append_of_lt _ _ (Nat.pos_of_ne_zero h0) h1]
  by_cases h2 : k = 32
  · subst h2
    simp [Pair.eval, Expr.eval, hl, shiftLeft_append_of_ge _ _ (Nat.le_refl 32)]
  · simp [h0, h1, h2, hk, Pair.eval, Expr.eval, hl,
      shiftLeft_append_of_ge _ _ (show 32 ≤ k by omega)]

/-! ## Variables and declarations -/

/-- A `u64` variable is the pair of the values of its two halves. -/
theorem Pair.eval_var {env : Env} {n : String} {mh ml : Bool} {h l : BitVec 32}
    (hh : env.lookup (n ++ "_hi") = some (mh, h)) (hl : env.lookup (n ++ "_lo") = some (ml, l)) :
    (Pair.var n).eval env = some (h ++ l) := by
  simp [Pair.eval, Pair.var, Expr.eval, hh, hl]

/-- Declaring a pair binds its two halves to the halves of its value, where the lower half does
not read the name of the upper one (`Expr.reads`; see `Pair.decl`). -/
theorem execStmts_pairDecl {env : Env} {n : String} {p : Pair} {v : BitVec 64}
    (h : p.eval env = some v) (hr : p.lo.reads (n ++ "_hi") = false) :
    execStmts env (Pair.decl n p) =
      some ((n ++ "_lo", true, U64.lo v) :: (n ++ "_hi", true, U64.hi v) :: env) := by
  simp [Pair.decl, execStmts, Stmt.exec, Pair.eval_hi h, Expr.eval_cons_of_not_reads env _ hr,
    Pair.eval_lo h]


/-! ## Shared partial products

A product of two pairs computes the upper word of the product of the lower halves
(`mulHiExpr`) from four 16-bit partial products, and the expression tree has two of them
twice. The rewrite `Ir.ArrayProgram.rewrite` computes each of them once, also where a
declaration and a result have them in common. In `sharedProducts`, the body declares
`b = a * c`, and a result is the upper half of `a * e`, where `e` has the lower half of `c`:
the two products have `mulHi a.lo c.lo` and `a.hi * c.lo` in common. The expressions have 17
`u32` products; the rewritten program, whose value is that of the program
(`Ir.ArrayProgram.rewrite_eval`), has 8, no two of them the same expression, and so does the
cost of the lowered Rust and WGSL functions (`Evidentc.Cost`). The kernel evaluates the
rewrite one sharing at a time (`sharedProducts_rewrite` below): each step is a theorem of its
own, checked with `decide +kernel`, and the claims are decided on the program the steps give.
Decided in one check, the whole rewrite took about 2.6 GB more resident memory than the rest
of this module (3.3 GB in all, Lean v4.19.0 on x86_64 Linux, a run by hand), near the bound of
4 GiB of virtual memory under which the checks build it. -/

/-- `b = a * c`, and the results `b` and the upper half of `a * e`, where `e = (e_hi, c_lo)`. -/
def sharedProducts : ArrayProgram where
  params := ["a_hi", "a_lo", "c_hi", "c_lo", "e_hi"]
  body := Pair.decl "b" ((Pair.var "a").mul (Pair.var "c"))
  results := [.var "b_hi", .var "b_lo", ((Pair.var "a").mul ⟨.var "e_hi", .var "c_lo"⟩).hi]

/-- The products among the expressions of the declarations and the results of a program
without loops or assignments. -/
def products (p : ArrayProgram) : List Expr :=
  ((p.body.filterMap fun | .decl _ x => some x | _ => none) ++ p.results).flatMap Expr.subterms
    |>.filter fun | .mul _ _ => true | _ => false

#guard (products sharedProducts).length = 17
#guard (products sharedProducts.rewrite.1).length = 8
#guard (products sharedProducts.rewrite.1).eraseDups.length = 8
#guard [Cost.ofRustArray (sharedProducts.toRust "f"), Cost.ofWgslArray (sharedProducts.toWgsl "f")].map
    (Cost.count ·.tally.ops .mulU32) = [17, 17]
#guard [Cost.ofRustArray (sharedProducts.rewrite.1.toRust "f"),
    Cost.ofWgslArray (sharedProducts.rewrite.1.toWgsl "f")].map (Cost.count ·.tally.ops .mulU32) = [8, 8]
#guard [[1, 2, 3, 4, 5], [0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF],
    [0x12345678, 0x9ABCDEF0, 0x0F1E2D3C, 0x4B5A6978, 0x87968574]].all fun args =>
  sharedProducts.rewrite.1.eval args = sharedProducts.eval args

/-- The first candidate whose sharing with the name `shareName k` gives a checked program
other than `p`: the expression that the step `k` of `ArrayProgram.shareAll` shares. -/
private def shareChoice (p : ArrayProgram) (k : Nat) : Option Expr :=
  (shareCandidates p.shareable).find?
    (fun e => (p.share e (shareName k)).checked && p.share e (shareName k) != p)

private theorem shareAll_fst_of_shareChoice {p : ArrayProgram} {k fuel : Nat} {e : Expr}
    (h : shareChoice p k = some e) :
    (p.shareAll k (fuel + 1)).1 = ((p.share e (shareName k)).shareAll (k + 1) fuel).1 := by
  simp only [shareChoice] at h
  simp only [ArrayProgram.shareAll, h]

private theorem shareAll_fst_of_shareChoice_none {p : ArrayProgram} {k fuel : Nat}
    (h : shareChoice p k = none) : (p.shareAll k (fuel + 1)).1 = p := by
  simp only [shareChoice] at h
  simp only [ArrayProgram.shareAll, h]

/-- The rewrite of a program that folding leaves as it is, and where Horner's form does not
apply, is its sharing. -/
private theorem rewrite_fst_of_shareAll {p : ArrayProgram} (hc : p.foldConstants.checked = true)
    (hf : p.foldConstants = p) (hh : p.hornerCount = 0) :
    p.rewrite.1 = (p.shareAll 0 (p.shareable.flatMap Expr.subterms).length).1 := by
  simp only [ArrayProgram.rewrite, ArrayProgram.rewritten, ArrayProgram.rewriteCore, hc, if_true]
  rw [hf]
  simp [ArrayProgram.shareHorner, hh, ArrayProgram.shared]

/-- The subexpressions that the rewrite of `sharedProducts` shares, in order. -/
private def sharedProductsCandidates : List Expr :=
  let a := Expr.var "a_lo"
  let c := Expr.var "c_lo"
  [.add (mulHiExpr a c) (.mul (.var "a_hi") c), .mul (lo16Expr a) (hi16Expr c),
    .mul (hi16Expr a) (lo16Expr c), lo16Expr a, lo16Expr c, hi16Expr c, hi16Expr a]

/-- `sharedProducts` after the first `i` sharings of its rewrite. -/
private def sharedProductsAfter : Nat → ArrayProgram
  | 0 => sharedProducts
  | i + 1 => (sharedProductsAfter i).share (sharedProductsCandidates.getD i (.lit 0)) (shareName i)

private theorem sharedProducts_shareChoice_0 :
    shareChoice (sharedProductsAfter 0) 0 = some (sharedProductsCandidates.getD 0 (.lit 0)) := by
  decide +kernel

private theorem sharedProducts_shareChoice_1 :
    shareChoice (sharedProductsAfter 1) 1 = some (sharedProductsCandidates.getD 1 (.lit 0)) := by
  decide +kernel

private theorem sharedProducts_shareChoice_2 :
    shareChoice (sharedProductsAfter 2) 2 = some (sharedProductsCandidates.getD 2 (.lit 0)) := by
  decide +kernel

private theorem sharedProducts_shareChoice_3 :
    shareChoice (sharedProductsAfter 3) 3 = some (sharedProductsCandidates.getD 3 (.lit 0)) := by
  decide +kernel

private theorem sharedProducts_shareChoice_4 :
    shareChoice (sharedProductsAfter 4) 4 = some (sharedProductsCandidates.getD 4 (.lit 0)) := by
  decide +kernel

private theorem sharedProducts_shareChoice_5 :
    shareChoice (sharedProductsAfter 5) 5 = some (sharedProductsCandidates.getD 5 (.lit 0)) := by
  decide +kernel

private theorem sharedProducts_shareChoice_6 :
    shareChoice (sharedProductsAfter 6) 6 = some (sharedProductsCandidates.getD 6 (.lit 0)) := by
  decide +kernel

private theorem sharedProducts_shareChoice_7 : shareChoice (sharedProductsAfter 7) 7 = none := by
  decide +kernel

/-- The rewritten `sharedProducts`, from the steps of its sharing. -/
private theorem sharedProducts_rewrite : sharedProducts.rewrite.1 = sharedProductsAfter 7 :=
  calc sharedProducts.rewrite.1
    _ = ((sharedProductsAfter 0).shareAll 0 83).1 :=
      rewrite_fst_of_shareAll (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ = ((sharedProductsAfter 1).shareAll 1 82).1 :=
      shareAll_fst_of_shareChoice sharedProducts_shareChoice_0
    _ = ((sharedProductsAfter 2).shareAll 2 81).1 :=
      shareAll_fst_of_shareChoice sharedProducts_shareChoice_1
    _ = ((sharedProductsAfter 3).shareAll 3 80).1 :=
      shareAll_fst_of_shareChoice sharedProducts_shareChoice_2
    _ = ((sharedProductsAfter 4).shareAll 4 79).1 :=
      shareAll_fst_of_shareChoice sharedProducts_shareChoice_3
    _ = ((sharedProductsAfter 5).shareAll 5 78).1 :=
      shareAll_fst_of_shareChoice sharedProducts_shareChoice_4
    _ = ((sharedProductsAfter 6).shareAll 6 77).1 :=
      shareAll_fst_of_shareChoice sharedProducts_shareChoice_5
    _ = ((sharedProductsAfter 7).shareAll 7 76).1 :=
      shareAll_fst_of_shareChoice sharedProducts_shareChoice_6
    _ = sharedProductsAfter 7 := shareAll_fst_of_shareChoice_none sharedProducts_shareChoice_7

example : sharedProducts.checked = true ∧ sharedProducts.rewrite.1.checked = true ∧
    (products sharedProducts.rewrite.1).length = 8 ∧
    (products sharedProducts.rewrite.1).eraseDups.length = 8 := by
  rw [sharedProducts_rewrite]
  decide +kernel

/-! ## A named rewritten program with one result

`mixHi` is the upper word of the first two steps of the mixing of SplitMix64; its
expressions have 17 `u32` products, and its rewrite shares 11 subexpressions. The theorems
about the name `mixHiRewritten` follow from `Program.rewrite_checked` and
`Program.rewrite_eval`, and the check of `mixHi` is decided on the program before the rewrite,
so the kernel does not evaluate the rewrite (`Program.rewrite`). With the rewrite as the pair
it computes, checking these two theorems ran out of 8 GiB of virtual memory after 55 s
(Lean v4.19.0 on x86_64 Linux, a run by hand). -/

/-- The upper word of the first two steps of the mixing of SplitMix64 on
`z = s + 0x9E3779B97F4A7C15` (`z ^ (z >> 30)` times `0xBF58476D1CE4E5B9`, then the same with
`>> 27` and `0x94D049BB133111EB`), from the halves `s_hi` and `s_lo` of the state `s`. -/
def mixHi : Program where
  params := ["s_hi", "s_lo"]
  body := Pair.decl "z" ((Pair.var "s").add (.lit 0x9E3779B97F4A7C15)) ++
    Pair.decl "y" (((Pair.var "z").xor ((Pair.var "z").shr 30)).mul (.lit 0xBF58476D1CE4E5B9))
  result := (((Pair.var "y").xor ((Pair.var "y").shr 27)).mul (.lit 0x94D049BB133111EB)).hi

#guard (products mixHi.toArray).length = 17
#guard mixHi.rewrite.2.shared.length = 11

/-- `mixHi` after the rewrites, by name. -/
def mixHiRewritten : Program := mixHi.rewrite.1

theorem mixHiRewritten_checked : mixHiRewritten.checked = true :=
  Program.rewrite_checked _ (by decide)

theorem mixHiRewritten_eval (args : List (BitVec 32)) :
    mixHiRewritten.eval args = mixHi.eval args :=
  Program.rewrite_eval _ _

end Evidentc.Ir.U64
