import Evidentc.Ir

/-!
# The output functions of xoshiro128++ and xoshiro128**

xoshiro128++ and xoshiro128** (Blackman and Vigna, "Scrambled linear pseudorandom number
generators", ACM Transactions on Mathematical Software 47(4), 2021) share a 128-bit state
`s[0..3]` of four `u32` words and its linear update. They differ in the output function
(the scrambler), which reads the state before the update. In the reference C code of the
authors, with `rotl(x, k) = (x << k) | (x >> (32 - k))` and `uint32_t` arithmetic:

```
xoshiro128++: result = rotl(s[0] + s[3], 7) + s[0]
xoshiro128**: result = rotl(s[1] * 5, 7) * 9
```

This model is these two output functions, not the state update. `plusPlus` and
`starStar` are the reference, written as above with `BitVec 32` (whose `+` and `*` are
modulo `2^32`).

`plusPlusProgram` and `starStarProgram` are straight-line programs (`Evidentc.Ir`) that use
the wrapping `+` and `*` and the rotation of the IR. `plusPlusProgram_eval` and
`starStarProgram_eval` prove that they return the reference on every input. The proofs
use `BitVec.rotateLeft_def` of Lean core, not `bv_decide`, so they do not trust the
compiler (`Lean.ofReduceBool`).
-/

namespace Xoshiro128Output

open Evidentc

/-! ## Reference -/

/-- `rotl(x, k)` of the reference C code. -/
def rotl (x : BitVec 32) (k : Nat) : BitVec 32 := (x <<< k) ||| (x >>> (32 - k))

/-- The xoshiro128++ output of a state whose first and last words are `s0` and `s3`. -/
def plusPlus (s0 s3 : BitVec 32) : BitVec 32 := rotl (s0 + s3) 7 + s0

/-- The xoshiro128** output of a state whose second word is `s1`. -/
def starStar (s1 : BitVec 32) : BitVec 32 := rotl (s1 * 5) 7 * 9

/-- Known values, by evaluation in the kernel: the state `{1, 2, 3, 4}`, and the words
`0x9e3779b9` and `0x7f4a7c15`, where the sum and the product wrap. -/
theorem reference_vectors :
    plusPlus 1 4 = 0x281 ∧ starStar 2 = 0x2d00 ∧
      plusPlus 0x9e3779b9 0x7f4a7c15 = 0x5f3260c7 ∧ starStar 0x9e3779b9 = 0xe032c2e3 := by
  decide

/-! ## The straight-line programs -/

open Ir in
/-- xoshiro128++: `rotl(s0 + s3, 7) + s0`. -/
def plusPlusProgram : Program where
  params := ["s0", "s3"]
  body := []
  result := .add (.rotl (.add (.var "s0") (.var "s3")) 7) (.var "s0")

open Ir in
/-- xoshiro128**: `rotl(s1 * 5, 7) * 9`. -/
def starStarProgram : Program where
  params := ["s1"]
  body := []
  result := .mul (.rotl (.mul (.var "s1") (.lit 5)) 7) (.lit 9)

theorem plusPlusProgram_checked : plusPlusProgram.checked = true := by decide

theorem starStarProgram_checked : starStarProgram.checked = true := by decide

/-! ## Equivalence -/

/-- The rotation of the IR is `rotl` of the reference, for an amount below 32. -/
theorem rotateLeft_eq_rotl (x : BitVec 32) (k : Nat) (h : k < 32) : x.rotateLeft k = rotl x k := by
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h, rotl]

/-- The xoshiro128++ program returns the reference on every pair of words. -/
theorem plusPlusProgram_eval (s0 s3 : BitVec 32) :
    plusPlusProgram.eval [s0, s3] = some (plusPlus s0 s3) := by
  have hp : plusPlusProgram.params.Nodup ∧ [s0, s3].length = plusPlusProgram.params.length :=
    ⟨by decide, rfl⟩
  rw [Ir.Program.eval, if_pos hp, plusPlus, ← rotateLeft_eq_rotl _ 7 (by decide)]
  rfl

/-- The xoshiro128** program returns the reference on every word. -/
theorem starStarProgram_eval (s1 : BitVec 32) :
    starStarProgram.eval [s1] = some (starStar s1) := by
  have hp : starStarProgram.params.Nodup ∧ [s1].length = starStarProgram.params.length :=
    ⟨by decide, rfl⟩
  rw [Ir.Program.eval, if_pos hp, starStar, ← rotateLeft_eq_rotl _ 7 (by decide)]
  rfl

end Xoshiro128Output
