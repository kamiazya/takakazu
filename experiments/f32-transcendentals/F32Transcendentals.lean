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
-- atan2: the program, its lowerings and its values at the pairs of zeros and of infinities, and
-- the mutants of the negative controls.
import F32Transcendentals.Atan2
import F32Transcendentals.Atan2Mutant
-- The hue kernel: `cos` and `sin` of the guarded `atan2(b, a)`, and its mutants.
import F32Transcendentals.Hue
import F32Transcendentals.HueMutant
