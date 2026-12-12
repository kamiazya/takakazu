import PrefixXor.Reference
import Evidentc.Ir.U64

/-!
# The prefix XOR of a `u32` word, and of a `u64` mask as two words, as IR programs

On a word, the prefix XOR takes five shift-and-xor steps, `x ^= x << 1`, `x ^= x << 2`,
`x ^= x << 4`, `x ^= x << 8`, `x ^= x << 16` (`spread`): after the steps with the shifts `1`
to `d`, bit `i` of `x` is the xor of bits `i - 2d + 1` to `i` of `q` (those that exist), and
after the shift by 16 that is every bit from `0` to `i` (`getLsbD_spread`, by induction over the
steps, `getLsbD_step`). An incoming state that is set inverts the whole mask (`parity_eq_xor`),
which the program writes with `select`, and the outgoing state is the top bit, `m >> 31`.

The state is a word: the incoming state is set exactly when the word is not zero, and the
outgoing state is the word `0` or `1`. So the outgoing word of one call is a valid incoming
word of the next.

`program` is the function on one word, with parameters `q` and `s` and results the mask and
the outgoing state; `program_eval` proves that it returns `prefixXor q (s != 0)` (`words`) on
every pair of words. `program64` is the function on a `u64` mask as two words, upper first,
with the state passed from the lower word to the upper word inside the program;
`program64_eval` proves that it returns the halves of `prefixXor q (s != 0)` for the
`BitVec 64` mask `q` on every mask and state, from `program_eval`'s lemmas and the composition
`prefixXor_append`. `program_chain` connects the composition to the program: two calls, the
second on the outgoing state of the first, give the masks and the state of one scan over the
concatenation of their words.

None of the proofs uses `bv_decide`, so none trusts the compiler (`Lean.ofReduceBool`).
-/

namespace PrefixXor

open Evidentc Evidentc.Ir

/-! ## The shift-and-xor steps -/

/-- One step: `x ^ (x << d)`. -/
def step {n : Nat} (x : BitVec n) (d : Nat) : BitVec n := x ^^^ x <<< d

/-- The five steps on a word. -/
def spread (q : BitVec 32) : BitVec 32 := step (step (step (step (step q 1) 2) 4) 8) 16

/-- If bit `i` of `x` is the xor of the `d` bits of `q` up to `i` (the parity from
`i + 1 - d` to `i + 1`), bit `i` of `step x d` is the xor of the `2d` bits up to `i`. -/
theorem getLsbD_step {n : Nat} (q x : BitVec n) (d : Nat)
    (hx : ∀ i, i < n → x.getLsbD i = (parity q false (i + 1) ^^ parity q false (i + 1 - d))) :
    ∀ i, i < n →
      (step x d).getLsbD i = (parity q false (i + 1) ^^ parity q false (i + 1 - 2 * d)) := by
  intro i hi
  rw [step, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hx i hi]
  by_cases h : i < d
  · rw [show i + 1 - d = 0 by omega, show i + 1 - 2 * d = 0 by omega]
    simp [h]
  · rw [hx (i - d) (by omega), show i - d + 1 = i + 1 - d by omega,
      show i + 1 - d - d = i + 1 - 2 * d by omega]
    simp [h, hi]

/-- Bit `i` of `spread q`, for `i < 32`, is the parity of bits `0` to `i` of `q`. -/
theorem getLsbD_spread (q : BitVec 32) :
    ∀ i, i < 32 → (spread q).getLsbD i = parity q false (i + 1) := by
  have h0 : ∀ i, i < 32 → q.getLsbD i = (parity q false (i + 1) ^^ parity q false (i + 1 - 1)) := by
    intro i _
    rw [Nat.add_sub_cancel, parity]
    cases q.getLsbD i <;> cases parity q false i <;> rfl
  have h5 := getLsbD_step q _ 16 (getLsbD_step q _ 8 (getLsbD_step q _ 4
    (getLsbD_step q _ 2 (getLsbD_step q _ 1 h0))))
  intro i hi
  rw [spread, h5 i hi, show i + 1 - 2 * 16 = 0 by omega]
  simp [parity]

/-- The mask of the program: `spread q`, inverted when the state word `s` is not zero. -/
def mask (q s : BitVec 32) : BitVec 32 := if s == 0 then spread q else ~~~spread q

/-- The mask of the program is the prefix XOR of `q` from the state `s != 0`. -/
theorem mask_eq (q s : BitVec 32) : mask q s = (prefixXor q (s != 0)).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [(getLsbD_prefixXor q (s != 0)).1 i hi, parity_eq_xor, mask]
  by_cases hs : s = 0
  · subst hs
    simp [getLsbD_spread q i hi]
  · have h1 : (s == 0) = false := by simpa using hs
    have h2 : (s != 0) = true := by simpa using hs
    rw [h1, h2, if_neg (by decide), BitVec.getLsbD_not, getLsbD_spread q i hi]
    simp [hi]

/-- The word `1` for `true` and `0` for `false`. -/
def bit (b : Bool) : BitVec 32 := if b then 1 else 0

/-- The top bit of a word, shifted down, is the word `0` or `1`. -/
theorem ushiftRight_31 (m : BitVec 32) : m >>> 31 = bit (m.getLsbD 31) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_ushiftRight]
  by_cases h : j = 0
  · subst h
    cases hm : m.getLsbD 31 <;> simp [bit, hm]
  · rw [BitVec.getLsbD_of_ge m (31 + j) (by omega)]
    cases m.getLsbD 31 <;> simp [bit, h]

/-- The outgoing state word of the program is the outgoing state of the prefix XOR. -/
theorem mask_ushiftRight (q s : BitVec 32) :
    mask q s >>> 31 = bit (prefixXor q (s != 0)).2 := by
  rw [ushiftRight_31, mask_eq, (getLsbD_prefixXor q (s != 0)).1 31 (by decide),
    (getLsbD_prefixXor q (s != 0)).2]

theorem bit_ne_zero (b : Bool) : (bit b != 0) = b := by
  cases b <;> rfl

/-! ## The programs -/

/-- The statements that compute the mask `m` of the word `q` from the state word `s`: the five
steps, declared as `pre1` to `pre5`, then `m = select(!pre5, pre5, s == 0)` (WGSL order). -/
def scanStmts (pre q s m : String) : List Stmt :=
  let v (k : String) : String := pre ++ k
  [.decl (v "1") (.xor (.var q) (.shl (.var q) 1)),
   .decl (v "2") (.xor (.var (v "1")) (.shl (.var (v "1")) 2)),
   .decl (v "3") (.xor (.var (v "2")) (.shl (.var (v "2")) 4)),
   .decl (v "4") (.xor (.var (v "3")) (.shl (.var (v "3")) 8)),
   .decl (v "5") (.xor (.var (v "4")) (.shl (.var (v "4")) 16)),
   .decl m (.select .eq (.var s) (.lit 0) (.var (v "5")) (.not (.var (v "5"))))]

/-- The prefix XOR of a word `q` from the state word `s` (set when not zero): returns the mask
and the outgoing state word (`0` or `1`). -/
def program : ArrayProgram where
  params := ["q", "s"]
  body := scanStmts "x" "q" "s" "m"
  results := [.var "m", .shr (.var "m") 31]

/-- The prefix XOR of the `u64` mask `q_hi ++ q_lo` from the state word `s`: the lower word
first, then the upper word from its outgoing state `c`. Returns the halves of the mask, upper
first, and the outgoing state word. -/
def program64 : ArrayProgram where
  params := ["q_hi", "q_lo", "s"]
  body := scanStmts "l" "q_lo" "s" "m_lo" ++ [.decl "c" (.shr (.var "m_lo") 31)] ++
    scanStmts "h" "q_hi" "c" "m_hi"
  results := [.var "m_hi", .var "m_lo", .shr (.var "m_hi") 31]

theorem program_checked : program.checked = true := by decide

theorem program64_checked : program64.checked = true := by decide

/-- The words of a mask and an outgoing state. -/
def words (r : BitVec 32 × Bool) : List (BitVec 32) := [r.1, bit r.2]

/-- The words of a `u64` mask, upper half first, and an outgoing state. -/
def words64 (r : BitVec 64 × Bool) : List (BitVec 32) := [U64.hi r.1, U64.lo r.1, bit r.2]

/-! ## Equivalence -/

/-- The program evaluates to the mask and its top bit (by unfolding the semantics). -/
theorem program_eval_mask (q s : BitVec 32) :
    program.eval [q, s] = some [mask q s, mask q s >>> 31] := by
  rw [ArrayProgram.eval, if_pos ⟨by decide, rfl⟩]
  rfl

/-- The program returns the prefix XOR of `q` from the state `s != 0`, on every pair of words. -/
theorem program_eval (q s : BitVec 32) :
    program.eval [q, s] = some (words (prefixXor q (s != 0))) := by
  rw [program_eval_mask, mask_ushiftRight, mask_eq]
  rfl

/-- The `u64` program evaluates to the masks of the two words, the upper one from the top bit
of the lower one (by unfolding the semantics). -/
theorem program64_eval_mask (qh ql s : BitVec 32) :
    program64.eval [qh, ql, s] =
      some [mask qh (mask ql s >>> 31), mask ql s, mask qh (mask ql s >>> 31) >>> 31] := by
  rw [ArrayProgram.eval, if_pos ⟨by decide, rfl⟩]
  rfl

/-- The `u64` program returns the halves of the prefix XOR of the 64-bit mask `q` from the
state `s != 0`, on the halves of every mask and every state word. -/
theorem program64_eval (q : BitVec 64) (s : BitVec 32) :
    program64.eval [U64.hi q, U64.lo q, s] = some (words64 (prefixXor q (s != 0))) := by
  rw [program64_eval_mask, mask_ushiftRight, mask_ushiftRight, mask_eq, mask_eq, bit_ne_zero,
    ← U64.hi_append_lo q, prefixXor_append, words64, U64.hi_append, U64.lo_append,
    U64.hi_append, U64.lo_append]

/-- The composition, on the program: a call on the word `lo` from the state word `s`, then a
call on the word `hi` from the outgoing state word of the first, return the masks and the
outgoing state of one prefix XOR over the 64-bit concatenation `hi ++ lo`. -/
theorem program_chain (lo hi s m₁ c₁ m₂ c₂ : BitVec 32)
    (h₁ : program.eval [lo, s] = some [m₁, c₁]) (h₂ : program.eval [hi, c₁] = some [m₂, c₂]) :
    prefixXor (hi ++ lo) (s != 0) = (m₂ ++ m₁, c₂ != 0) := by
  rw [program_eval] at h₁ h₂
  simp only [words, Option.some.injEq, List.cons.injEq, and_true] at h₁ h₂
  rw [← h₁.2, bit_ne_zero] at h₂
  rw [prefixXor_append, ← h₁.1, ← h₂.1, ← h₂.2, bit_ne_zero]

end PrefixXor
