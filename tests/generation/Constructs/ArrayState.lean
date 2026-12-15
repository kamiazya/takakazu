import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# A four-word state step: returned as an array, and applied in place

A test fixture for two constructs of the lowerings of `Evidentc.Ir`
(`Evidentc.Ir.RustLower`, `Evidentc.Ir.WgslLower`):

* a function that returns an array, `[u32; 4]` in Rust and `array<u32, 4>` in WGSL
  (`Evidentc.Ir.ArrayProgram.toRust?`, `toWgsl?`): `array_state_next`;
* a function that stores a whole array through a pointer parameter, `state: &mut [u32; 4]` in
  Rust and `state: ptr<function, array<u32, 4>>` in WGSL, whose last statement is
  `*state = [..]` and `*state = array<u32, 4>(..)`
  (`Evidentc.Ir.ArrayProgram.toRustInPlace?`, `toWgslInPlace?`): `array_state_advance`.

The arithmetic is the linear state update of xoshiro128++ and xoshiro128** (Blackman and
Vigna, "Scrambled linear pseudorandom number generators", ACM Transactions on Mathematical
Software 47(4), 2021). With `rotl(x, k) = (x << k) | (x >> (32 - k))` on `uint32_t`, it is:

```
const uint32_t t = s[1] << 9;
s[2] ^= s[0];
s[3] ^= s[1];
s[1] ^= s[2];
s[0] ^= s[3];
s[2] ^= t;
s[3] = rotl(s[3], 11);
```

`next` is the value model, written as above on `BitVec 32`. `program` is the IR program
(`Evidentc.Ir.ArrayProgram`) with the four words of the state as parameters and the four words
of the next state as results. `program_eval` proves that it returns the words of `next` on
every state; `nextRust_eval`, `nextWgsl_eval`, `advanceRust_run` and `advanceWgsl_run` compose
it with the lowering theorems of `Evidentc.Ir`. No proof uses `bv_decide`, so none trusts
`Lean.ofReduceBool`.
-/

namespace Constructs.ArrayState

open Evidentc

/-! ## Value model -/

/-- `rotl(x, k)` of the C code above. -/
def rotl (x : BitVec 32) (k : Nat) : BitVec 32 := (x <<< k) ||| (x >>> (32 - k))

/-- A state of four words. -/
structure State where
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  deriving Repr, DecidableEq

/-- The words of the state, in order. -/
def State.words (s : State) : List (BitVec 32) := [s.s0, s.s1, s.s2, s.s3]

/-- The next state, line by line as in the C code. -/
def next (s : State) : State :=
  let t := s.s1 <<< 9
  let s2 := s.s2 ^^^ s.s0
  let s3 := s.s3 ^^^ s.s1
  let s1 := s.s1 ^^^ s2
  let s0 := s.s0 ^^^ s3
  let s2 := s2 ^^^ t
  let s3 := rotl s3 11
  ⟨s0, s1, s2, s3⟩

/-- Known values, by evaluation in the kernel: the state `{1, 2, 3, 4}`, a state where every
line changes bits, and the all-ones state, where the shift by 9 and the rotation cut bits off
and the words wrap around. -/
theorem reference_vectors :
    next ⟨1, 2, 3, 4⟩ = ⟨7, 0, 0x402, 0x3000⟩ ∧
      next ⟨0x9e3779b9, 0x7f4a7c15, 0xf39cc060, 0x5ced2a14⟩ =
        ⟨0xbd902fb8, 0x12e1c5cc, 0xf95393d9, 0x3ab0091d⟩ ∧
      next ⟨0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff⟩ =
        ⟨0xffffffff, 0xffffffff, 0xfffffe00, 0⟩ := by
  decide

/-! ## IR program -/

open Ir in
/-- The step with the four words of the state as parameters and the four words of the next
state as results. The body copies the state into four variables and updates them as the C
code does; `s1 << 9` reads the parameter, the word before the update, which is `t`. -/
def program : ArrayProgram where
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

/-- The name of the state array of the in-place functions. -/
def stateName : String := "state"

theorem program_checked : program.checked = true := by decide

theorem program_inPlaceChecked : program.inPlaceChecked stateName = true := by decide

/-- The rotation of the IR is `rotl`, for an amount below 32. -/
theorem rotateLeft_eq_rotl (x : BitVec 32) (k : Nat) (h : k < 32) :
    x.rotateLeft k = rotl x k := by
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h, rotl]

/-- The program returns the words of the next state on the words of every state. -/
theorem program_eval (s : State) : program.eval s.words = some (next s).words := by
  have hp : program.params.Nodup ∧ s.words.length = program.params.length :=
    ⟨by decide, rfl⟩
  rw [Ir.ArrayProgram.eval, if_pos hp, next, ← rotateLeft_eq_rotl _ 11 (by decide)]
  rfl

/-! ## Rust and WGSL -/

def nextFnName : String := "array_state_next"

def advanceFnName : String := "array_state_advance"

/-- The Rust AST of the function that returns the next state as `[u32; 4]`. -/
def nextRust : Rust.ArrayFnDef := program.toRust nextFnName

/-- The WGSL AST of the function that returns the next state as `array<u32, 4>`. -/
def nextWgsl : Wgsl.ArrayFnDef := program.toWgsl nextFnName

/-- The Rust AST of the function that stores the next state through `&mut [u32; 4]`. -/
def advanceRust : Rust.InPlaceFnDef := program.toRustInPlace advanceFnName stateName

/-- The WGSL AST of the function that stores the next state through
`ptr<function, array<u32, 4>>`. -/
def advanceWgsl : Wgsl.InPlaceFnDef := program.toWgslInPlace advanceFnName stateName

theorem program_toRust? : program.toRust? nextFnName = .ok nextRust := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos program_checked]
  rfl

theorem program_toWgsl? : program.toWgsl? nextFnName = .ok nextWgsl := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos program_checked]
  rfl

theorem program_toRustInPlace? :
    program.toRustInPlace? advanceFnName stateName = .ok advanceRust := by
  unfold Ir.ArrayProgram.toRustInPlace?
  rw [if_pos program_inPlaceChecked]
  rfl

theorem program_toWgslInPlace? :
    program.toWgslInPlace? advanceFnName stateName = .ok advanceWgsl := by
  unfold Ir.ArrayProgram.toWgslInPlace?
  rw [if_pos program_inPlaceChecked]
  rfl

/-- The Rust function `array_state_next` returns the words of the next state on every
state. -/
theorem nextRust_eval (s : State) : nextRust.eval s.words = some (next s).words := by
  rw [program.toRust?_eval nextFnName nextRust program_toRust?, program_eval]

/-- The WGSL function `array_state_next` returns the words of the next state on every
state. -/
theorem nextWgsl_eval (s : State) : nextWgsl.eval s.words = some (next s).words := by
  rw [program.toWgsl?_eval nextFnName nextWgsl program_toWgsl?, program_eval]

/-- The Rust function `array_state_advance`, called on an array that holds a state, leaves
the next state in that array. -/
theorem advanceRust_run (s : State) : advanceRust.run s.words = some (next s).words := by
  rw [program.toRustInPlace?_run advanceFnName stateName advanceRust program_toRustInPlace?,
    program_eval]

/-- The WGSL function `array_state_advance`, called on a pointer to an array that holds a
state, leaves the next state in that array. -/
theorem advanceWgsl_run (s : State) : advanceWgsl.run s.words = some (next s).words := by
  rw [program.toWgslInPlace?_run advanceFnName stateName advanceWgsl program_toWgslInPlace?,
    program_eval]

end Constructs.ArrayState
