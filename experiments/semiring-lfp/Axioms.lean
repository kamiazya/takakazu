import SemiringLfp
-- H1: the two walk predicates
#print axioms SemiringLfp.lfpGraph_E
#print axioms SemiringLfp.path_iff
-- H2, H3b: P-LFP
#print axioms SemiringLfp.atMost_eq_iter_lt
#print axioms SemiringLfp.atMost_ge
#print axioms SemiringLfp.atMost_eq_iter_ge
#print axioms SemiringLfp.atMost_eq_iter
-- H4: the least fixed point
#print axioms SemiringLfp.atMost_eq_lfp
#print axioms SemiringLfp.atMost_eq_lfp_of_le
-- H5: stabilization re-derived
#print axioms SemiringLfp.stable_of_lfp
-- Negative controls
#print axioms SemiringLfp.Controls.off_by_one
#print axioms SemiringLfp.Controls.outEdge_not_edgesIn
#print axioms SemiringLfp.Controls.out_of_range_edge
#print axioms SemiringLfp.Controls.before_lfp
#print axioms SemiringLfp.Controls.source_out_of_range
