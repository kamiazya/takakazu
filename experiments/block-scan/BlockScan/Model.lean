import BlockScan.Summary
import PrefixXor.Model

/-!
# The block step as an IR program

`program` is the block step on one block of 32 positions: the parameters are the class masks
`q` (quotes), `sep` (separators) and `nl` (line breaks) and the state word `s` (inside quotes
exactly when it is not zero), and the results are the masks of the structural separators and
line breaks and the outgoing state word, `0` or `1`. Its body is the prefix XOR of `q` from the
state, the statements of `PrefixXor.program` (`PrefixXor.scanStmts`), then the complement `o`
of the prefix mask, which the two results keep with `&`. The outgoing state is bit 31 of the
prefix mask, as in `PrefixXor.program`, so the outgoing word of one call is a valid incoming
word of the next.

`program_eval` proves that the program returns the reference block step
(`BlockScan.blockRef`) on every four words, from `PrefixXor.mask_eq` and `BlockScan.blockRef_eq`;
`program_bytes` states it on the class masks of every 32 bytes (`BlockScan.scanBytes`).
`program_chain` is the composition on the program: two calls, the second from the outgoing
state word of the first, give the masks and the outgoing state of one scan over the 64
positions of the concatenated masks (`BlockScan.blockRef_append`), and so of 64 bytes
(`program_chain_bytes`, from `BlockScan.scanBytes_64`). `program_summary` connects the
summary of `BlockScan.Summary` to the program: the outgoing state word from the state `0`.

None of the proofs uses `bv_decide`, so none trusts the compiler (`Lean.ofReduceBool`).
-/

namespace BlockScan

open Evidentc Evidentc.Ir
open PrefixXor (scanStmts mask mask_eq mask_ushiftRight bit bit_ne_zero prefixXor)

/-- The block step: the prefix XOR of the quote mask `q` from the state word `s`, then the
separators and line breaks where the prefix mask is clear. Returns the structural separators,
the structural line breaks and the outgoing state word (`0` or `1`). -/
def program : ArrayProgram where
  params := ["q", "sep", "nl", "s"]
  body := scanStmts "x" "q" "s" "m" ++ [.decl "o" (.not (.var "m"))]
  results := [.and (.var "sep") (.var "o"), .and (.var "nl") (.var "o"), .shr (.var "m") 31]

theorem program_checked : program.checked = true := by decide

/-- The words of a scan of 32 positions: the two masks and the outgoing state word. -/
def words (r : Scan 32) : List (BitVec 32) := [r.sep, r.nl, bit r.inQuote]

/-- The program evaluates to the masks kept by the complement of the prefix mask, and its top
bit (by unfolding the semantics). -/
theorem program_eval_mask (q sep nl s : BitVec 32) :
    program.eval [q, sep, nl, s] =
      some [sep &&& ~~~mask q s, nl &&& ~~~mask q s, mask q s >>> 31] := by
  rw [ArrayProgram.eval, if_pos ⟨by decide, rfl⟩]
  rfl

/-- The program returns the reference block step on the masks `q`, `sep` and `nl` from the
state `s != 0`, on every four words. -/
theorem program_eval (q sep nl s : BitVec 32) :
    program.eval [q, sep, nl, s] = some (words (blockRef q sep nl (s != 0))) := by
  rw [program_eval_mask, mask_ushiftRight, mask_eq, blockRef_eq]
  rfl

/-- On bytes: the program on the class masks of the bytes `b 0`, ..., `b 31` of the dialect
`d` returns the byte-by-byte reference scan of those bytes from the state `s != 0`. -/
theorem program_bytes (d : Dialect) (b : Nat → BitVec 8) (s : BitVec 32) :
    program.eval [classMask b d.quote 32, classMask b d.sep 32, classMask b d.nl 32, s] =
      some (words (scanBytes 32 d b (s != 0))) := by
  rw [program_eval, scanBytes_eq_blockRef]

/-- The composition, on the program: a call on the masks of the lower block from the state word
`s`, then a call on the masks of the upper block from the outgoing state word of the first,
return the masks and the outgoing state of one reference scan over the 64 positions. -/
theorem program_chain (ql sl nl qh sh nh s a₁ b₁ c₁ a₂ b₂ c₂ : BitVec 32)
    (h₁ : program.eval [ql, sl, nl, s] = some [a₁, b₁, c₁])
    (h₂ : program.eval [qh, sh, nh, c₁] = some [a₂, b₂, c₂]) :
    blockRef (qh ++ ql) (sh ++ sl) (nh ++ nl) (s != 0) = ⟨a₂ ++ a₁, b₂ ++ b₁, c₂ != 0⟩ := by
  rw [program_eval] at h₁ h₂
  simp only [words, Option.some.injEq, List.cons.injEq, and_true] at h₁ h₂
  rw [← h₁.2.2, bit_ne_zero] at h₂
  rw [blockRef_append, ← h₁.1, ← h₁.2.1, ← h₂.1, ← h₂.2.1, ← h₂.2.2, bit_ne_zero]
  rfl

/-- The composition on bytes: two calls, on the class masks of the bytes `0` to `31` and then
of the bytes `32` to `63` from the outgoing state word of the first, return the byte-by-byte
reference scan of the 64 bytes. -/
theorem program_chain_bytes (d : Dialect) (b : Nat → BitVec 8) (s a₁ b₁ c₁ a₂ b₂ c₂ : BitVec 32)
    (h₁ : program.eval [classMask b d.quote 32, classMask b d.sep 32, classMask b d.nl 32, s] =
      some [a₁, b₁, c₁])
    (h₂ : program.eval [classMask (fun k => b (k + 32)) d.quote 32,
      classMask (fun k => b (k + 32)) d.sep 32, classMask (fun k => b (k + 32)) d.nl 32, c₁] =
      some [a₂, b₂, c₂]) :
    scanBytes 64 d b (s != 0) = ⟨a₂ ++ a₁, b₂ ++ b₁, c₂ != 0⟩ := by
  rw [← program_chain _ _ _ _ _ _ s a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂, ← classMask_add, ← classMask_add,
    ← classMask_add, ← scanBytes_eq_blockRef]

/-- The summary of a block (`BlockScan.Block.summary`) is the outgoing state word of the
program from the state word `0`. -/
theorem program_summary (q sep nl : BitVec 32) :
    (program.eval [q, sep, nl, 0]).map (·[2]?) = some (some (bit (Block.summary ⟨q, sep, nl⟩))) := by
  rw [program_eval]
  rfl

end BlockScan
