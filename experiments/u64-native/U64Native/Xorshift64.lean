import U64Native.Kernels

/-!
# A third kernel: the xorshift64 step

`step` is the 64-bit xorshift generator with the shift triple (13, 7, 17) of the article
"Xorshift RNGs" (Journal of Statistical Software, volume 8, issue 14, 2003). Its pair program
`stepProgram` is lowered with the lowerings that exist already: natively by `toNative?`
(`step_toNative?`), and with pairs to Rust and WGSL by the library after its rewrites. No
lowering code is added for it.

Two programs that pass the IR's check are refused by the native lowering: `stepSwapped`, with
the two halves of the declaration `a` exchanged, at the read-back (`stepSwapped_lift`), and
`stepHiRead`, whose one read of `x` reads `x_hi` for both words, at the comparison with the
given program (`stepHiRead_lift`: the read-back succeeds).
-/

namespace U64Native.Xorshift64

open Evidentc Evidentc.Ir Evidentc.Ir.U64

/-- The xorshift64 step: `x ^= x << 13; x ^= x >> 7; x ^= x << 17`. -/
def step (x : BitVec 64) : BitVec 64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

def stepName : String := "xorshift64_step"

/-- `b ^ (b << 17)`. -/
def stepOut : Pair := (Pair.var "b").xor ((Pair.var "b").shl 17)

/-- `step` as a program over `u32` words. -/
def stepProgram : ArrayProgram where
  params := ["x_hi", "x_lo"]
  body := Pair.decl "a" ((Pair.var "x").xor ((Pair.var "x").shl 13)) ++
    Pair.decl "b" ((Pair.var "a").xor ((Pair.var "a").shr 7))
  results := [stepOut.hi, stepOut.lo]

/-- The native function that `stepProgram` is predicted to lower to. -/
def stepNative : Rust.FnDef :=
  ⟨stepName, ["x"], [("a", .xor (.var "x") (.shl (.var "x") 13)),
    ("b", .xor (.var "a") (.shr (.var "a") 7))], [.xor (.var "b") (.shl (.var "b") 17)]⟩

theorem stepProgram_checked : stepProgram.checked = true := by decide

/-- The native lowering of `stepProgram` is `stepNative` (by evaluation in the kernel). -/
theorem step_toNative? : toNative? stepName stepProgram = .ok stepNative := by decide +kernel

/-- The native function returns `step x`, on every `x`. -/
theorem stepNative_eval (x : BitVec 64) : stepNative.eval [x] = some [step x] := by
  simp [stepNative, Rust.FnDef.eval, Rust.execLets, Rust.Expr.eval, Rust.Env.lookup]
  rfl

/-- The pair program returns the halves of `step x` on the halves of every `x`, from
`stepNative_eval` and `toNative?_eval`. -/
theorem stepProgram_eval (x : BitVec 64) :
    stepProgram.eval [U64.hi x, U64.lo x] = some (halves [step x]) := by
  have := toNative?_eval stepName stepProgram stepNative step_toNative? [x]
  rw [stepNative_eval] at this
  exact this.symm

/-! ## The pair Rust and WGSL functions -/

def stepRewrite : ArrayProgram × Log := stepProgram.rewrite
def stepRewritten : ArrayProgram := stepProgram.rewrite.1
def stepPairRust : Rust.ArrayFnDef := stepRewritten.toRust stepName
def stepWgsl : Wgsl.ArrayFnDef := stepRewritten.toWgsl stepName

theorem step_toRust? : stepProgram.rewrite.1.toRust? stepName = .ok stepPairRust := by
  unfold ArrayProgram.toRust?; rw [if_pos (ArrayProgram.rewrite_checked _ stepProgram_checked)]; rfl
theorem step_toWgsl? : stepProgram.rewrite.1.toWgsl? stepName = .ok stepWgsl := by
  unfold ArrayProgram.toWgsl?; rw [if_pos (ArrayProgram.rewrite_checked _ stepProgram_checked)]; rfl

theorem stepPairRust_eval (x : BitVec 64) :
    stepPairRust.eval [U64.hi x, U64.lo x] = some (halves [step x]) := by
  rw [ArrayProgram.rewrite_toRust?_eval stepName stepProgram stepPairRust step_toRust?,
    stepProgram_eval]

theorem stepWgsl_eval (x : BitVec 64) :
    stepWgsl.eval [U64.hi x, U64.lo x] = some (halves [step x]) := by
  rw [ArrayProgram.rewrite_toWgsl?_eval stepName stepProgram stepWgsl step_toWgsl?,
    stepProgram_eval]

/-! ## Negative controls: checked programs that the native lowering refuses -/

/-- `stepProgram` with the halves of the declaration of `a` exchanged. -/
def stepSwapped : ArrayProgram :=
  let p := (Pair.var "x").xor ((Pair.var "x").shl 13)
  { stepProgram with body := [.decl "a_hi" p.lo, .decl "a_lo" p.hi] ++ stepProgram.body.drop 2 }

theorem stepSwapped_checked : stepSwapped.checked = true := by decide
/-- Refused at the read-back. -/
theorem stepSwapped_lift : liftProgram stepName stepSwapped = none := by decide
theorem stepSwapped_refused : (toNative? stepName stepSwapped).toBool = false := by decide

/-- `stepProgram` with the lower word of the first read of `x` replaced by a read of `x_hi`. -/
def stepHiRead : ArrayProgram :=
  let x : Pair := ⟨.var "x_hi", .var "x_hi"⟩
  { stepProgram with
    body := Pair.decl "a" (x.xor ((Pair.var "x").shl 13)) ++ stepProgram.body.drop 2 }

theorem stepHiRead_checked : stepHiRead.checked = true := by decide
/-- The read-back takes the pair as `x`, so the refusal is the comparison's. -/
theorem stepHiRead_lift : liftProgram stepName stepHiRead = some stepNative := by
  -- The elaborator's `decide` gets stuck in `String.dropEnd`; the kernel reduces it.
  first | decide | decide +kernel
theorem stepHiRead_refused : (toNative? stepName stepHiRead).toBool = false := by
  -- The elaborator's `decide` gets stuck in `String.dropEnd`; the kernel reduces it.
  first | decide | decide +kernel

end U64Native.Xorshift64
