import U64Native.Lower

/-!
# The kernels: SplitMix64's mix, and two SplitMix64 outputs

The reference is SplitMix64 as `experiments/splitmix64` defines it (`Splitmix64/Model.lean`:
`Splitmix64.gamma`, `m1`, `m2`, `mix`, `next`, `outputs`), transcribed here on `BitVec 64`
with the same definitions; `reference_vectors` checks the same known values as
`Splitmix64.reference_vectors`, by evaluation in the kernel. This package does not require
that experiment, so that the lowering (`U64Native.Lower`) depends on Lean core and evidentc
only.

* `mix z`: the output function of SplitMix64, `z = (z ^ (z >> 30)) * m1;
  z = (z ^ (z >> 27)) * m2; z ^ (z >> 31)`.
* `seed s`: the first two outputs of SplitMix64 from the state `s` (`outputs 2 s`), which
  seed the four words of a xoshiro128++ state. How the two outputs are packed into the four
  words is not part of the kernel.

Each kernel is one pair program (`mixProgram`, `seedProgram`), written with the pair
expressions of `Evidentc.Ir.U64`. It is lowered three times: to Rust with pairs and to WGSL
(the library's lowerings, after its rewrites), and to Rust with `u64` (`U64Native.toNative?`).
The value of the native function is evaluated directly on `BitVec 64` (`mixNative_eval`,
`seedNative_eval`); the value of the pair program then follows from `toNative?_eval`
(`mixProgram_eval`, `seedProgram_eval`), and that of the pair Rust and WGSL functions from the
library's lowering theorems.
-/

namespace U64Native

open Evidentc Evidentc.Ir Evidentc.Ir.U64

/-! ## Reference -/

/-- The increment of the state, `0x9e3779b97f4a7c15`. -/
def gamma : BitVec 64 := 0x9e3779b97f4a7c15

/-- The first multiplier of the output mix. -/
def m1 : BitVec 64 := 0xbf58476d1ce4e5b9

/-- The second multiplier of the output mix. -/
def m2 : BitVec 64 := 0x94d049bb133111eb

/-- The output function of SplitMix64, applied to the incremented state. -/
def mix (z : BitVec 64) : BitVec 64 :=
  let z := (z ^^^ (z >>> 30)) * m1
  let z := (z ^^^ (z >>> 27)) * m2
  z ^^^ (z >>> 31)

/-- One call of SplitMix64's `next()` on the state `x`: the next state, and the output. -/
def next (x : BitVec 64) : BitVec 64 × BitVec 64 :=
  let x := x + gamma
  (x, mix x)

/-- The outputs of `n` calls from the state `x`. -/
def outputs : Nat → BitVec 64 → List (BitVec 64)
  | 0, _ => []
  | n + 1, x => (next x).2 :: outputs n (next x).1

/-- The first two outputs from the state `s`. -/
def seed (s : BitVec 64) : List (BitVec 64) := outputs 2 s

/-- The known values of `Splitmix64.reference_vectors`. -/
theorem reference_vectors :
    outputs 5 1234567 =
        [6457827717110365317, 3203168211198807973, 9817491932198370423,
          4593380528125082431, 16408922859458223821] ∧
      outputs 3 0 = [0xe220a8397b1dcdaf, 0x6e789e6aa1b965f4, 0x06c45d188009454f] ∧
      outputs 2 0xffffffffffffffff = [0xe4d971771b652c20, 0xe99ff867dbf682c9] := by
  decide

/-! ## Pair programs -/

/-- `a = z ^ (z >> 30)`, `b = a * m1`, `c = b ^ (b >> 27)`, `d = c * m2`, each 64-bit value
as two `u32` variables. -/
def mixBody (z a b c d : String) : List Stmt :=
  Pair.decl a ((Pair.var z).xor ((Pair.var z).shr 30)) ++
    (Pair.decl b ((Pair.var a).mul (Pair.lit m1)) ++
    (Pair.decl c ((Pair.var b).xor ((Pair.var b).shr 27)) ++
    Pair.decl d ((Pair.var c).mul (Pair.lit m2))))

/-- `d ^ (d >> 31)`. -/
def mixOut (d : String) : Pair := (Pair.var d).xor ((Pair.var d).shr 31)

/-- `mix` as a program over `u32` words. -/
def mixProgram : ArrayProgram where
  params := ["z_hi", "z_lo"]
  body := mixBody "z" "a" "b" "c" "d"
  results := [(mixOut "d").hi, (mixOut "d").lo]

/-- `seed` as a program over `u32` words: `x = s + gamma`, its mix, `y = x + gamma`, its mix. -/
def seedProgram : ArrayProgram where
  params := ["s_hi", "s_lo"]
  body := Pair.decl "x" ((Pair.var "s").add (Pair.lit gamma)) ++
    (mixBody "x" "a" "b" "c" "d" ++
    (Pair.decl "y" ((Pair.var "x").add (Pair.lit gamma)) ++
    mixBody "y" "e" "f" "g" "h"))
  results := [(mixOut "d").hi, (mixOut "d").lo, (mixOut "h").hi, (mixOut "h").lo]

theorem mixProgram_checked : mixProgram.checked = true := by decide
theorem seedProgram_checked : seedProgram.checked = true := by decide

/-! ## The native Rust functions -/

def mixName : String := "splitmix64_mix"
def seedName : String := "splitmix64_seed"

/-- The bindings of `mix` of `z`, named `a` to `d`. -/
def mixLets (z a b c d : String) : List (String × Rust.Expr) :=
  [(a, .xor (.var z) (.shr (.var z) 30)), (b, .mul (.var a) (.lit m1)),
    (c, .xor (.var b) (.shr (.var b) 27)), (d, .mul (.var c) (.lit m2))]

def mixNative : Rust.FnDef :=
  ⟨mixName, ["z"], mixLets "z" "a" "b" "c" "d", [.xor (.var "d") (.shr (.var "d") 31)]⟩

def seedNative : Rust.FnDef :=
  ⟨seedName, ["s"],
    [("x", .add (.var "s") (.lit gamma))] ++ mixLets "x" "a" "b" "c" "d" ++
      [("y", .add (.var "x") (.lit gamma))] ++ mixLets "y" "e" "f" "g" "h",
    [.xor (.var "d") (.shr (.var "d") 31), .xor (.var "h") (.shr (.var "h") 31)]⟩

/-- Equality of lowering results is decidable (Lean core has no such instance for `Except`);
`decide +kernel` evaluates the lowerings below with it. -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse fun e => h (by cases e; rfl)
  | .error x, .error y =>
    if h : x = y then isTrue (by rw [h]) else isFalse fun e => h (by cases e; rfl)
  | .ok _, .error _ => isFalse fun e => by cases e
  | .error _, .ok _ => isFalse fun e => by cases e

/-- The native lowering of `mixProgram` is `mixNative` (by evaluation in the kernel,
`decide +kernel`; with Lean v4.36 the elaborator's `rfl` does not reduce it). -/
theorem mix_toNative? : toNative? mixName mixProgram = .ok mixNative := by decide +kernel

theorem seed_toNative? : toNative? seedName seedProgram = .ok seedNative := by decide +kernel

/-- The native function returns `mix z`, on every `z`. -/
theorem mixNative_eval (z : BitVec 64) : mixNative.eval [z] = some [mix z] := by
  simp [mixNative, mixLets, Rust.FnDef.eval, Rust.execLets, Rust.Expr.eval, Rust.Env.lookup]
  rfl

/-- The native function returns the first two outputs from `s`, on every `s`. -/
theorem seedNative_eval (s : BitVec 64) : seedNative.eval [s] = some (seed s) := by
  simp [seedNative, mixLets, Rust.FnDef.eval, Rust.execLets, Rust.Expr.eval, Rust.Env.lookup]
  rfl

/-! ## The pair programs, from the native functions -/

/-- The pair program returns the halves of `mix z` on the halves of every `z`, from
`mixNative_eval` and the lowering theorem `toNative?_eval`. -/
theorem mixProgram_eval (z : BitVec 64) :
    mixProgram.eval [U64.hi z, U64.lo z] = some (halves [mix z]) := by
  have := toNative?_eval mixName mixProgram mixNative mix_toNative? [z]
  rw [mixNative_eval] at this
  exact this.symm

theorem seedProgram_eval (s : BitVec 64) :
    seedProgram.eval [U64.hi s, U64.lo s] = some (halves (seed s)) := by
  have := toNative?_eval seedName seedProgram seedNative seed_toNative? [s]
  rw [seedNative_eval] at this
  exact this.symm

/-! ## The pair Rust and WGSL functions

As in `experiments/splitmix64` (`Splitmix64/Kernel.lean`): the rewritten program is named, so
that the theorems about it do not make the kernel evaluate the rewrite. -/

def mixRewrite : ArrayProgram × Log := mixProgram.rewrite
def seedRewrite : ArrayProgram × Log := seedProgram.rewrite
def mixRewritten : ArrayProgram := mixProgram.rewrite.1
def seedRewritten : ArrayProgram := seedProgram.rewrite.1

theorem mixRewritten_checked : mixRewritten.checked = true :=
  ArrayProgram.rewrite_checked _ mixProgram_checked
theorem seedRewritten_checked : seedRewritten.checked = true :=
  ArrayProgram.rewrite_checked _ seedProgram_checked

def mixPairRust : Rust.ArrayFnDef := mixRewritten.toRust mixName
def seedPairRust : Rust.ArrayFnDef := seedRewritten.toRust seedName
def mixWgsl : Wgsl.ArrayFnDef := mixRewritten.toWgsl mixName
def seedWgsl : Wgsl.ArrayFnDef := seedRewritten.toWgsl seedName

theorem mix_toRust? : mixProgram.rewrite.1.toRust? mixName = .ok mixPairRust := by
  unfold ArrayProgram.toRust?; rw [if_pos (ArrayProgram.rewrite_checked _ mixProgram_checked)]; rfl
theorem seed_toRust? : seedProgram.rewrite.1.toRust? seedName = .ok seedPairRust := by
  unfold ArrayProgram.toRust?; rw [if_pos (ArrayProgram.rewrite_checked _ seedProgram_checked)]; rfl
theorem mix_toWgsl? : mixProgram.rewrite.1.toWgsl? mixName = .ok mixWgsl := by
  unfold ArrayProgram.toWgsl?; rw [if_pos (ArrayProgram.rewrite_checked _ mixProgram_checked)]; rfl
theorem seed_toWgsl? : seedProgram.rewrite.1.toWgsl? seedName = .ok seedWgsl := by
  unfold ArrayProgram.toWgsl?; rw [if_pos (ArrayProgram.rewrite_checked _ seedProgram_checked)]; rfl

theorem mixPairRust_eval (z : BitVec 64) :
    mixPairRust.eval [U64.hi z, U64.lo z] = some (halves [mix z]) := by
  rw [ArrayProgram.rewrite_toRust?_eval mixName mixProgram mixPairRust mix_toRust?,
    mixProgram_eval]

theorem seedPairRust_eval (s : BitVec 64) :
    seedPairRust.eval [U64.hi s, U64.lo s] = some (halves (seed s)) := by
  rw [ArrayProgram.rewrite_toRust?_eval seedName seedProgram seedPairRust seed_toRust?,
    seedProgram_eval]

theorem mixWgsl_eval (z : BitVec 64) :
    mixWgsl.eval [U64.hi z, U64.lo z] = some (halves [mix z]) := by
  rw [ArrayProgram.rewrite_toWgsl?_eval mixName mixProgram mixWgsl mix_toWgsl?,
    mixProgram_eval]

theorem seedWgsl_eval (s : BitVec 64) :
    seedWgsl.eval [U64.hi s, U64.lo s] = some (halves (seed s)) := by
  rw [ArrayProgram.rewrite_toWgsl?_eval seedName seedProgram seedWgsl seed_toWgsl?,
    seedProgram_eval]

theorem mixWgsl_noConstArith : mixWgsl.noConstArith = true :=
  mixProgram.rewrite.1.toWgsl?_noConstArith mixName mixWgsl mix_toWgsl?
theorem seedWgsl_noConstArith : seedWgsl.noConstArith = true :=
  seedProgram.rewrite.1.toWgsl?_noConstArith seedName seedWgsl seed_toWgsl?

/-! ## The lowering refuses what is not a pair program

The negative control 3 of the pre-registration: `mixProgram` with the two halves of its first
declaration exchanged (`a_hi` declared with the lower half, `a_lo` with the upper half) is a
checked program of the IR, and the native lowering refuses it. -/

/-- `mixProgram` with the halves of the declaration of `a` exchanged. -/
def mixSwapped : ArrayProgram :=
  let p := (Pair.var "z").xor ((Pair.var "z").shr 30)
  { mixProgram with
    body := [.decl "a_hi" p.lo, .decl "a_lo" p.hi] ++ (mixBody "z" "a" "b" "c" "d").drop 2 }

theorem mixSwapped_checked : mixSwapped.checked = true := by decide

theorem mixSwapped_refused : (toNative? mixName mixSwapped).toBool = false := by decide

end U64Native
