-- The natural logarithm: the program and its Rust and WGSL lowerings.
import F32Transcendentals.Log
import F32Transcendentals.LogKernel
-- sin and cos: the programs and their lowerings, and the mutants of the negative controls.
import F32Transcendentals.SinCos
import F32Transcendentals.SinCosMutant
-- The shading kernel sin(ln x): the program, its lowerings, and the mutants of the negative
-- controls.
import F32Transcendentals.Rings
import F32Transcendentals.RingsMutant
-- Two Gaussian bumps: two copies of the core's exponential spliced into one program
-- (Evidentc.Ir.Exp.decls), and its lowerings.
import F32Transcendentals.Bumps
-- The exponent of x read from its exponent field (FExpr.exponentField): the program and its
-- lowerings.
import F32Transcendentals.Bits
