import EvidenceBasis

/-! The axioms of every theorem declared in the modules of this experiment (generated from the
environment: the theorems whose declaring module is under `EvidenceBasis`, without the
equations, injectivity and size lemmas that Lean derives). `check.sh` accepts `propext`,
`Classical.choice` and `Quot.sound` only. -/

-- EvidenceBasis.Basis
#print axioms EvidenceBasis.Assumed.name_injective
#print axioms EvidenceBasis.Assumed.not_inputsBelow65536
#print axioms EvidenceBasis.Basis.proofAssuming_nil
#print axioms EvidenceBasis.Exhaustive.count_eq
#print axioms EvidenceBasis.Exhaustive.ordered
#print axioms EvidenceBasis.Sampled.count_eq
#print axioms EvidenceBasis.Sampled.inside
#print axioms EvidenceBasis.Sampled.proper
#print axioms EvidenceBasis.allowing_names
#print axioms EvidenceBasis.assuming_not_chosen
#print axioms EvidenceBasis.candidate_claims_status
#print axioms EvidenceBasis.candidate_claims_subject
#print axioms EvidenceBasis.claims_status
#print axioms EvidenceBasis.claims_subject
#print axioms EvidenceBasis.exhaustive_foreign
#print axioms EvidenceBasis.measured_not_chosen
#print axioms EvidenceBasis.measured_tested
#print axioms EvidenceBasis.mem_claims
#print axioms EvidenceBasis.not_chosen_of_unsatisfied
#print axioms EvidenceBasis.not_satisfied_of_carried
#print axioms EvidenceBasis.not_satisfied_of_tested
#print axioms EvidenceBasis.proofAssuming_carried
#print axioms EvidenceBasis.proof_proven
#print axioms EvidenceBasis.sampled_foreign

-- EvidenceBasis.Cases
#print axioms EvidenceBasis.Cases.direct2_spec
#print axioms EvidenceBasis.Cases.directFn2_code
#print axioms EvidenceBasis.Cases.directFn_code
#print axioms EvidenceBasis.Cases.direct_not_spec_full
#print axioms EvidenceBasis.Cases.direct_spec
#print axioms EvidenceBasis.Cases.direct_spec_assuming
#print axioms EvidenceBasis.Cases.e3_not_chosen
#print axioms EvidenceBasis.Cases.e3_not_unconditional
#print axioms EvidenceBasis.Cases.splitFn_code
#print axioms EvidenceBasis.Cases.split_spec
