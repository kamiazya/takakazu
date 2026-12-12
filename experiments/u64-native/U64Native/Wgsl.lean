import U64Native.Xorshift64

/-!
# The native Rust value equals the WGSL value

For each kernel and every list of `u64` arguments, the halves of what the native Rust AST
returns are what the WGSL AST returns on the halves of the arguments, under the two target
semantics (`U64Native.Rust.FnDef.eval`, `Evidentc.Wgsl.ArrayFnDef.eval`). A corollary of
`toNative?_eval` and the library's `Evidentc.Ir.ArrayProgram.rewrite_toWgsl?_eval`; nothing
here says that a GPU computes the WGSL semantics.
-/

namespace U64Native

open Evidentc Evidentc.Ir

theorem native_eq_wgsl {name : String} {p : ArrayProgram} {f : Rust.FnDef} {g : Wgsl.ArrayFnDef}
    (hf : toNative? name p = .ok f) (hg : p.rewrite.1.toWgsl? name = .ok g)
    (args : List (BitVec 64)) : (f.eval args).map halves = g.eval (halves args) := by
  rw [toNative?_eval name p f hf, ArrayProgram.rewrite_toWgsl?_eval name p g hg]

theorem mixNative_wgsl (args : List (BitVec 64)) :
    (mixNative.eval args).map halves = mixWgsl.eval (halves args) :=
  native_eq_wgsl mix_toNative? mix_toWgsl? args

theorem seedNative_wgsl (args : List (BitVec 64)) :
    (seedNative.eval args).map halves = seedWgsl.eval (halves args) :=
  native_eq_wgsl seed_toNative? seed_toWgsl? args

theorem stepNative_wgsl (args : List (BitVec 64)) :
    (Xorshift64.stepNative.eval args).map halves = Xorshift64.stepWgsl.eval (halves args) :=
  native_eq_wgsl Xorshift64.step_toNative? Xorshift64.step_toWgsl? args

end U64Native
