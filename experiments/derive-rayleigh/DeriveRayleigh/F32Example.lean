import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# An f32 program of the shared IR that uses most f32 constructs, for rustc and naga

`f32Example` is an `f32` program of the shared IR (`Evidentc.Ir.F32Program`) that uses
every `f32` construct of the IR except `sqrt`, `trunc` and the bit cast (whose printed forms ir-fuzz compiles): `+`, `-`, `*`, `/`, a decimal literal, an `f32` parameter,
the conversion of `u32` values to `f32`, a power (`v ^ 3`, printed as
`((v) * (v)) * (v)`), and an `f32` declaration that the result reads twice, after `u32` statements (a declaration and an assignment) on `u32` parameters. It is not part of the Rayleigh model; it exists so that
`check.sh` lowers it with the shared checked lowerings (`Evidentc.Ir.F32Program.toRust?`,
`Evidentc.Ir.F32Program.toWgsl?`), prints it (`generate f32-example rust` and
`generate f32-example wesl`), and compiles the Rust with rustc and validates the WGSL with
naga through the shared checker, as it does for the Rayleigh function, which uses only
`*`, `/` and literals.

The declared `u32` variable is assigned after its declaration, so the `let mut` that the
Rust lowering prints for it is used mutably and rustc's `unused_mut` lint (denied by
`-D warnings`) does not fire. The `f32` declaration is printed as `let v: f32 = ...;` in both
Rust and WGSL, without `mut`.
-/

namespace DeriveRayleigh

open Evidentc

def f32ExampleName : String := "f32_ops"

/-- `t = a ^ (b << 3); t = t + a * 5;`, then the `f32` declaration `v = (t as f32) * w`, then
`(v ^ 3 + ((a >> 8) as f32) / 1.5) - v`. -/
def f32Example : Ir.F32Program where
  params := [("a", .u32), ("b", .u32), ("w", .f32)]
  body := [
    .decl "t" (.xor (.var "a") (.shl (.var "b") 3)),
    .assign "t" (.add (.var "t") (.mul (.var "a") (.lit 5)))]
  decls := [("v", .mul (.ofU32 (.var "t")) (.var "w"))]
  result :=
    .sub
      (.add (.pow "v" 3) (.div (.ofU32 (.shr (.var "a") 8)) (.lit 15 1)))
      (.var "v")

#guard f32Example.checked
-- a = 256, b = 0: t = 256 + 1280 = 1536; v = 1536 * 1.0; (v * v) * v + 1 / 1.5 - v in
-- binary32 (RNE), with the one value of v read at each use.
#guard f32Example.eval [.inl 256, .inl 0, .inr 0x3F800000] =
  let v := Binary32.mul (Binary32.ofU32 1536) 0x3F800000
  some (Binary32.sub (Binary32.add (Binary32.mul (Binary32.mul v v) v)
    (Binary32.div (Binary32.ofU32 1) (Binary32.ofDecimal 15 1))) v)

/-- The checked lowerings of `f32Example` to the Rust and WGSL ASTs. -/
def f32ExampleAsts : Except String (Rust.F32FnDef × Wgsl.F32FnDef) := do
  let r ← f32Example.toRust? f32ExampleName
  let w ← f32Example.toWgsl? f32ExampleName
  pure (r, w)

end DeriveRayleigh
