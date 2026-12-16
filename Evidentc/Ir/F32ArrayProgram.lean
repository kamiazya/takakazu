import Evidentc.Ir.F32ArrayProgram.Defs
import Evidentc.Ir.F32ArrayProgram.ToArray
import Evidentc.Ir.F32ArrayProgram.Target
import Evidentc.Ir.F32ArrayProgram.Lower
import Evidentc.Ir.F32ArrayProgram.Share

/-!
# `f32` programs with several results

`Evidentc.Ir.F32ArrayProgram` is an `f32` program of the IR with a list of results in place of
the one result of `F32Program`. The modules below it hold:

* `.Defs`: the program, its semantics over every binary32 interface (`evalWith`) and its check
  (`checked`);
* `.ToArray`: `F32Program.toArray`, which keeps the value and the check;
* `.Target`: the Rust function that returns `[f32; N]` and the WGSL function that returns
  `array<f32, N>` (`Rust.F32ArrayFnDef`, `Wgsl.F32ArrayFnDef`), their semantics and printers;
* `.Lower`: the lowerings to them (`toRust?`, `toWgsl?`) and the theorems that the lowered
  functions return the list the program returns;
* `.Share`: the sharing of a subexpression across the results and the trailing declarations,
  after the expansion of the powers (`rewrite`), and the theorems that it keeps the value and
  the check.
-/
