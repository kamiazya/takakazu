import AssumedOpsBound

/-! The axioms of the theorems of the bound layer of experiments/assumed-ops, which its claims
`contract_instances`, `channel_bound_under_rust_contract`, `channel_bound_under_wgsl_contract`
and `exp_polynomial_error_bound` name (check.sh: scripts/check-axioms.py accepts `propext`,
`Classical.choice` and `Quot.sound` only). -/

-- H3: the contract instances.
#print axioms AssumedOps.Bound.rustExp_sub_wgslExp
#print axioms AssumedOps.Bound.poly_meets_wgslExp
#print axioms AssumedOps.Bound.three_not_wgslExp
#print axioms AssumedOps.Bound.three_not_rustExp
-- H4: the channel under each contract.
#print axioms AssumedOps.Bound.channel_error
#print axioms AssumedOps.Bound.channel_error_rust
#print axioms AssumedOps.Bound.channel_error_wgsl
-- The polynomial's bound (binary32-real).
#print axioms Binary32Real.exp_f32_error
