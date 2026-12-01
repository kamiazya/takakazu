import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# An f32 program of the shared IR that uses every f32 construct, for rustc and naga

`f32Example` is an `f32` program of the shared IR (`Evidentc.Ir.F32Program`) that uses
every `f32` construct of the IR: `+`, `-`, `*`, `/`, a decimal literal, an `f32` parameter,
and the conversion of `u32` values to `f32`, after `u32` statements (a declaration and an
assignment) on `u32` parameters. It is not part of the Rayleigh model; it exists so that
`check.sh` lowers it with the shared checked lowerings (`Evidentc.Ir.F32Program.toRust?`,
`Evidentc.Ir.F32Program.toWgsl?`), prints it (`generate f32-example rust` and
`generate f32-example wesl`), and compiles the Rust with rustc and validates the WGSL with
naga through the shared checker, as it does for the Rayleigh function, which uses only
`*`, `/` and literals.

The declared `u32` variable is assigned after its declaration, so the `let mut` that the
Rust lowering prints for it is used mutably and rustc's `unused_mut` lint (denied by
`-D warnings`) does not fire.
-/

namespace DeriveRayleigh

open Evidentc

def f32ExampleName : String := "f32_ops"

/-- `t = a ^ (b << 3); t = t + a * 5;` then
`((t as f32) * w + ((a >> 8) as f32) / 1.5) - w`. -/
def f32Example : Ir.F32Program where
  params := [("a", .u32), ("b", .u32), ("w", .f32)]
  body := [
    .decl "t" (.xor (.var "a") (.shl (.var "b") 3)),
    .assign "t" (.add (.var "t") (.mul (.var "a") (.lit 5)))]
  result :=
    .sub
      (.add (.mul (.ofU32 (.var "t")) (.var "w"))
        (.div (.ofU32 (.shr (.var "a") 8)) (.lit 15 1)))
      (.var "w")

#guard f32Example.checked
-- a = 256, b = 0: t = 256 + 1280 = 1536; 1536 * 1.0 + 1 / 1.5 - 1.0 in binary32 (RNE).
#guard f32Example.eval [.inl 256, .inl 0, .inr 0x3F800000] =
  some (Binary32.sub (Binary32.add (Binary32.mul (Binary32.ofU32 1536) 0x3F800000)
    (Binary32.div (Binary32.ofU32 1) (Binary32.ofDecimal 15 1))) 0x3F800000)

/-- The checked lowerings of `f32Example` to the Rust and WGSL ASTs. -/
def f32ExampleAsts : Except String (Rust.F32FnDef × Wgsl.F32FnDef) := do
  let r ← f32Example.toRust? f32ExampleName
  let w ← f32Example.toWgsl? f32ExampleName
  pure (r, w)

end DeriveRayleigh
