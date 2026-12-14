import Evidentc.Ir.Params.U32Target
import ScalarParams.Names

/-!
# `ScalarParams.U32Target`, moved to `Evidentc.Ir.Params.U32Target`

This module held the Rust and WGSL `u32` indexed functions with `u32` parameters, their semantics
and printers. They moved to the evidentc library, module `Evidentc.Ir.Params.U32Target`; this module
imports it and `ScalarParams.Names`, the names of the theorems and definitions before the move. It
stays under its old name because the governance units of scalar-params list it.
-/
