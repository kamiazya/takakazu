import Evidentc.Ir
import Std.Tactic.BVDecide

/-!
# Which bytes of a packed word equal a given byte

The model: a `u32` word holds four bytes, little-endian (byte `i` is bits `8i` to `8i + 7`),
and the result is a 4-bit mask whose bit `i` is set exactly when byte `i` of the word equals a
given byte. `matchMask` is the reference, written one byte at a time. Little-endian is the
order in which WGSL lays out a `u32` in memory (§ 14.4.4 Internal Layout of Values of the WGSL
specification), so byte `i` of a word read from `array<u32>` at index `k` is the byte at
offset `4k + i` of the buffer; `byteOf_pack` states the order for four bytes `b0`, ..., `b3`.

`program` computes the mask without looking at the bytes one by one (SWAR, SIMD within a
register): with `t = w ^ (c * 0x01010101)`, a byte of `t` is zero exactly where the byte of `w`
equals `c`, and `m = !(((t & 0x7F7F7F7F) + 0x7F7F7F7F) | t | 0x7F7F7F7F)` has the high bit of
each byte set exactly where that byte of `t` is zero. The low seven bits of a byte plus `0x7F`
are at most `0xFE`, so the sum carries nothing into the next byte, and no byte gives a false
positive. The four high bits are then moved to bits 0 to 3. The byte `c` is the low byte of
the second argument (`c & 0xFF`), so the program has the meaning of the reference on every
pair of words.

`program_eval` proves that the program returns the reference on every pair of words. Its last
step is `bv_decide`, so it trusts the Lean compiler through `Lean.ofReduceBool`, and so does
every theorem built on it. `byteOf_pack` and `program_checked` do not.
-/

namespace SwarByteEq

open Evidentc

/-- Byte `i` of a word, little-endian: bits `8i` to `8i + 7`. -/
def byteOf (w : BitVec 32) (i : Nat) : BitVec 8 := w.extractLsb' (8 * i) 8

/-- The reference, one byte at a time: bit `i` of the mask is set exactly when byte `i` of `w`
equals `c`. -/
def matchMask (w : BitVec 32) (c : BitVec 8) : BitVec 4 :=
  BitVec.ofBool (byteOf w 3 == c) ++ BitVec.ofBool (byteOf w 2 == c) ++
    BitVec.ofBool (byteOf w 1 == c) ++ BitVec.ofBool (byteOf w 0 == c)

/-- Bit `i` of the mask, for `i < 4`, is whether byte `i` equals `c`. -/
theorem getLsbD_matchMask (w : BitVec 32) (c : BitVec 8) :
    ∀ i, i < 4 → (matchMask w c).getLsbD i = (byteOf w i == c)
  | 0, _ | 1, _ | 2, _ | 3, _ => by
    simp only [matchMask, BitVec.getLsbD_append, BitVec.getLsbD_ofBool]
    simp
  | _ + 4, h => by omega

/-- The word of four bytes in little-endian order: `b0` is bits 0 to 7, `b3` bits 24 to 31. -/
def pack (b0 b1 b2 b3 : BitVec 8) : BitVec 32 := b3 ++ b2 ++ b1 ++ b0

/-- Byte `i` of the packed word is `bi`. -/
theorem byteOf_pack (b0 b1 b2 b3 : BitVec 8) :
    byteOf (pack b0 b1 b2 b3) 0 = b0 ∧ byteOf (pack b0 b1 b2 b3) 1 = b1 ∧
      byteOf (pack b0 b1 b2 b3) 2 = b2 ∧ byteOf (pack b0 b1 b2 b3) 3 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [byteOf, pack, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;>
    simp (disch := omega) [hi, if_pos, if_neg, show ∀ k, k + i - k = i by omega,
      show 16 + i - 8 - 8 = i by omega, show 24 + i - 8 - 8 - 8 = i by omega]

/-- Known values, by evaluation in the kernel. -/
theorem reference_vectors :
    matchMask 0x64636261 0x61 = 0b0001 ∧ matchMask 0x61626161 0x61 = 0b1011 ∧
      matchMask 0 0 = 0b1111 ∧ matchMask 0x00000100 0x01 = 0b0010 ∧
      matchMask 0x80808080 0x00 = 0b0000 := by
  decide

/-! ## The program -/

open Ir in
/-- The SWAR byte comparison: `w` is the packed word, the low byte of `c` the byte. -/
def program : Program where
  params := ["w", "c"]
  body := [
    .decl "t" (.xor (.var "w") (.mul (.and (.var "c") (.lit 0xFF)) (.lit 0x01010101))),
    .decl "m" (.not (.or (.or (.add (.and (.var "t") (.lit 0x7F7F7F7F)) (.lit 0x7F7F7F7F))
      (.var "t")) (.lit 0x7F7F7F7F)))]
  result := .or (.or (.and (.shr (.var "m") 7) (.lit 1)) (.and (.shr (.var "m") 14) (.lit 2)))
    (.or (.and (.shr (.var "m") 21) (.lit 4)) (.and (.shr (.var "m") 28) (.lit 8)))

theorem program_checked : program.checked = true := by decide

/-- The program returns the reference mask, zero-extended to a word, on every word `w` and
every word whose low byte is the byte compared (`bv_decide`). -/
theorem program_eval (w c : BitVec 32) :
    program.eval [w, c] = some ((matchMask w (c.setWidth 8)).setWidth 32) := by
  have hp : program.params.Nodup ∧ [w, c].length = program.params.length := ⟨by decide, rfl⟩
  rw [Ir.Program.eval, if_pos hp]
  show some _ = some _
  congr 1
  simp only [matchMask, byteOf]
  bv_decide

end SwarByteEq
