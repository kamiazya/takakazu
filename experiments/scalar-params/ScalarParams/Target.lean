import Evidentc.Ir.Params.Target
import ScalarParams.Names

/-!
# `ScalarParams.Target`, moved to `Evidentc.Ir.Params.Target`

This module held the Rust and WGSL `f32` indexed functions with scalar parameters, their semantics
and printers. They moved to the evidentc library, module `Evidentc.Ir.Params.Target`; this module
imports it and `ScalarParams.Names`, the names of the theorems and definitions before the move. It
stays under its old name because the governance units of scalar-params list it.
-/
