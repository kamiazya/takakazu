import ScalarParams.Ir
import ScalarParams.Target
import ScalarParams.Lower
import ScalarParams.U32Ir
import ScalarParams.U32Target
import ScalarParams.U32Lower

/-!
# The names before the move to evidentc

The programs with scalar parameters, their Rust and WGSL functions and the lowerings moved from
this experiment (namespaces `ScalarParams`, `ScalarParams.Rust`, `ScalarParams.Wgsl`) to the
evidentc library (`Evidentc.Ir.Params` and its submodules; namespaces `Evidentc.Ir`,
`Evidentc.Rust`, `Evidentc.Wgsl`). The claims of this experiment and the governance units of
scalar-params name the theorems and definitions by their names before the move, and the units list
the modules by their names before the move. Each of those modules (`ScalarParams.Ir`, `.Target`,
`.Lower`, `.U32Ir`, `.U32Target`, `.U32Lower`) now imports its library module and declares the
names that it held: each theorem with the moved theorem's statement, proven by it, and each
definition that the claims' scope names as the moved definition. This module imports all six.

The modules of this experiment that use the library (`ScalarParams.Wave`, `.Gather`, `.Mutant`,
`.U32Heat`, `.U32Mutant`) import none of them, so they see one name for each theorem.

This module depends on Lean core, evident-std and evidentc only.
-/
