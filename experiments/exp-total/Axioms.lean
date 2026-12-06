import ExpTotal

/-! The axioms of the theorems that the claims name (check.sh: scripts/check-axioms.py accepts
`propext`, `Classical.choice` and `Quot.sound` only). -/

-- H1: the program, the renaming, its value; the guard as a program.
#print axioms ExpTotal.expDecls_eq
#print axioms ExpTotal.program_checked
#print axioms ExpTotal.program_evalWith
#print axioms ExpTotal.program_eval
#print axioms ExpTotal.guarded_checked
#print axioms ExpTotal.guarded_evalWith
#print axioms ExpTotal.guarded_eval
#print axioms ExpTotal.lit_bits
-- H2: totality (core).
#print axioms ExpTotal.toU32_between
#print axioms ExpTotal.ofBits_shift_all
#print axioms ExpTotal.sVal_clamp
#print axioms ExpTotal.total
-- H3: special values (core).
#print axioms ExpTotal.value_of_isNaN
#print axioms ExpTotal.value_of_not_lt_H
#print axioms ExpTotal.value_of_lt_nx
-- H4: the clamp keeps `Exp.value` where u32(t) is in [1, 253] (core); the refuted sentence;
-- `Exp.value` beyond 87, recorded.
#print axioms ExpTotal.toU32_clamp
#print axioms ExpTotal.expC_eq_value
#print axioms ExpTotal.expC_ne_value
#print axioms ExpTotal.exp_value_beyond
-- H5–H9 (mathlib).
#print axioms ExpTotal.Bound.lt_iff
#print axioms ExpTotal.Bound.nx_exact
#print axioms ExpTotal.Bound.half_exact
#print axioms ExpTotal.Bound.square_err
#print axioms ExpTotal.Bound.exp_below_H
#print axioms ExpTotal.Bound.exp_from_H
#print axioms ExpTotal.Bound.exp_below_L
#print axioms ExpTotal.Bound.exp_at_L
#print axioms ExpTotal.Bound.exp_value_some
#print axioms ExpTotal.Bound.accepts_iff_bits
#print axioms ExpTotal.Bound.accepts_iff
#print axioms ExpTotal.Bound.guardVal_some
#print axioms ExpTotal.Bound.agree
#print axioms ExpTotal.Bound.error_normal
#print axioms ExpTotal.Bound.error_upper
#print axioms ExpTotal.Bound.overflow_boundary
#print axioms ExpTotal.Bound.error_lower
#print axioms ExpTotal.Bound.flush
-- H10: the lowerings.
#print axioms ExpTotal.toRust?_eq
#print axioms ExpTotal.toWgsl?_eq
#print axioms ExpTotal.rust_evalF32
#print axioms ExpTotal.wgsl_evalF32
#print axioms ExpTotal.wgsl_noConstArith
-- Negative controls, the kernel's halves, and control 2's real half.
#print axioms ExpTotal.Mutants.noClamp_none
#print axioms ExpTotal.Mutants.hLow_inf
#print axioms ExpTotal.Mutants.noInf_nan
#print axioms ExpTotal.Mutants.noFlush_nan
#print axioms ExpTotal.Mutants.nanZero_zero
#print axioms ExpTotal.Mutants.noHalving_bits
#print axioms ExpTotal.Mutants.p87_bits
#print axioms ExpTotal.Bound.hLow_refuted
