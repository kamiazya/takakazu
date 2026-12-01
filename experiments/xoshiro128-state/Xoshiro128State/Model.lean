import Evidentc.Ir

/-!
# The state update of xoshiro128++ and xoshiro128**

xoshiro128++ and xoshiro128** (Blackman and Vigna, "Scrambled linear pseudorandom number
generators", ACM Transactions on Mathematical Software 47(4), 2021) share a state `s[0..3]`
of four `u32` words and its linear update. In the reference C code of the authors, with
`rotl(x, k) = (x << k) | (x >> (32 - k))` on `uint32_t`, the update is:

```
const uint32_t t = s[1] << 9;
s[2] ^= s[0];
s[3] ^= s[1];
s[1] ^= s[2];
s[0] ^= s[3];
s[2] ^= t;
s[3] = rotl(s[3], 11);
```

This model is the update, not the output functions (those are the experiment
`xoshiro128-output`). `next` is the reference, written as above with `BitVec 32`, on a state
`State` of four words.

`nextProgram` is a program of the straight-line IR with several result words
(`Evidentc.Ir.ArrayProgram`): its parameters are the four words of the state, and its
results the four words of the next state. Every word is computed once, in four variables
that follow the C code; before this IR had several result words, each word of the next state
needed a program of its own, which recomputed the words it shares with the others.
`nextProgram_eval` proves that it returns the reference on every state, and
`nextProgram_inPlaceChecked` that it passes the check of the in-place lowering. The proofs
use `BitVec.rotateLeft_def` of Lean core, not `bv_decide`, so they do not trust the
compiler (`Lean.ofReduceBool`).
-/

namespace Xoshiro128State

open Evidentc

/-! ## Reference -/

/-- `rotl(x, k)` of the reference C code. -/
def rotl (x : BitVec 32) (k : Nat) : BitVec 32 := (x <<< k) ||| (x >>> (32 - k))

/-- The state: the words `s[0]`, `s[1]`, `s[2]` and `s[3]`. -/
structure State where
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  deriving Repr, DecidableEq

/-- The words of the state, in order. -/
def State.words (s : State) : List (BitVec 32) := [s.s0, s.s1, s.s2, s.s3]

/-- The state update of the reference C code, line by line. -/
def next (s : State) : State :=
  let t := s.s1 <<< 9
  let s2 := s.s2 ^^^ s.s0
  let s3 := s.s3 ^^^ s.s1
  let s1 := s.s1 ^^^ s2
  let s0 := s.s0 ^^^ s3
  let s2 := s2 ^^^ t
  let s3 := rotl s3 11
  ⟨s0, s1, s2, s3⟩

/-- Known values, by evaluation in the kernel: from the state `{1, 2, 3, 4}`, and from
`{0x9e3779b9, 0x7f4a7c15, 0xf39cc060, 0x5ced2a14}`, where every line changes bits; and the
all-ones state, where the shift by 9 and the rotation cut bits off. -/
theorem reference_vectors :
    next ⟨1, 2, 3, 4⟩ = ⟨7, 0, 0x402, 0x3000⟩ ∧
      next ⟨0x9e3779b9, 0x7f4a7c15, 0xf39cc060, 0x5ced2a14⟩ =
        ⟨0xbd902fb8, 0x12e1c5cc, 0xf95393d9, 0x3ab0091d⟩ ∧
      next ⟨0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff⟩ =
        ⟨0xffffffff, 0xffffffff, 0xfffffe00, 0⟩ := by
  decide

/-! ## The straight-line program -/

open Ir in
/-- The state update with the four words of the state as parameters and the four words of
the next state as results. The body copies the state into four variables and updates them
as the C code does; `s1 << 9` reads the parameter, the word before the update, which is `t`
of the C code. -/
def nextProgram : ArrayProgram where
  params := ["s0", "s1", "s2", "s3"]
  body := [
    .decl "a0" (.var "s0"), .decl "a1" (.var "s1"), .decl "a2" (.var "s2"),
    .decl "a3" (.var "s3"),
    .assign "a2" (.xor (.var "a2") (.var "a0")),
    .assign "a3" (.xor (.var "a3") (.var "a1")),
    .assign "a1" (.xor (.var "a1") (.var "a2")),
    .assign "a0" (.xor (.var "a0") (.var "a3")),
    .assign "a2" (.xor (.var "a2") (.shl (.var "s1") 9)),
    .assign "a3" (.rotl (.var "a3") 11)]
  results := [.var "a0", .var "a1", .var "a2", .var "a3"]

/-- The name of the state array in the in-place functions. -/
def stateName : String := "state"

theorem nextProgram_checked : nextProgram.checked = true := by decide

theorem nextProgram_inPlaceChecked : nextProgram.inPlaceChecked stateName = true := by decide

/-! ## Equivalence -/

/-- The rotation of the IR is `rotl` of the reference, for an amount below 32. -/
theorem rotateLeft_eq_rotl (x : BitVec 32) (k : Nat) (h : k < 32) : x.rotateLeft k = rotl x k := by
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h, rotl]

/-- The program returns the words of the next state on the words of every state. -/
theorem nextProgram_eval (s : State) : nextProgram.eval s.words = some (next s).words := by
  have hp : nextProgram.params.Nodup ∧ s.words.length = nextProgram.params.length :=
    ⟨by decide, rfl⟩
  rw [Ir.ArrayProgram.eval, if_pos hp, next, ← rotateLeft_eq_rotl _ 11 (by decide)]
  rfl

end Xoshiro128State
