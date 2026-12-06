import SemiringGraph
-- H1: semiring laws and homomorphisms
#print axioms SemiringGraph.boolSR_lawful
#print axioms SemiringGraph.boolSR_idem
#print axioms SemiringGraph.minPlus_lawful
#print axioms SemiringGraph.minPlus_idem
#print axioms SemiringGraph.minPlus_mulComm
#print axioms SemiringGraph.sat32_lawful
#print axioms SemiringGraph.sat32_idem
#print axioms SemiringGraph.clamp_hom
#print axioms SemiringGraph.supp_hom
#print axioms SemiringGraph.decode_clamp_iff
#print axioms SemiringGraph.xorSR_lawful
-- H2: dense semantics
#print axioms SemiringGraph.ident_mul
#print axioms SemiringGraph.mul_ident
#print axioms SemiringGraph.mmul_assoc
#print axioms SemiringGraph.mpow_add
#print axioms SemiringGraph.viter_unit
#print axioms SemiringGraph.atMost_eq_sum
#print axioms SemiringGraph.hom_mpow
#print axioms SemiringGraph.hom_atMost
-- H3, H4: Boolean reachability and min-plus walks
#print axioms SemiringGraph.bool_exact
#print axioms SemiringGraph.bool_atMost
#print axioms SemiringGraph.minPlus_exact
#print axioms SemiringGraph.minPlus_atMost
#print axioms SemiringGraph.Least.eq_inf_iff
#print axioms SemiringGraph.Least.eq_fin_iff
#print axioms SemiringGraph.supp_wAdj
#print axioms SemiringGraph.boolAdj_eq_toDense
-- H5: sparse equals dense
#print axioms SemiringGraph.vmulCoo_eq
#print axioms SemiringGraph.csrEntries_buildCsr
#print axioms SemiringGraph.vmulCsr_eq
-- H6: traversals
#print axioms SemiringGraph.bfJacobi_eq
#print axioms SemiringGraph.bfJacobi_least
#print axioms SemiringGraph.bfs_atMost
-- H7: finite precision
#print axioms SemiringGraph.sat_exact
#print axioms SemiringGraph.sat_atMost
#print axioms SemiringGraph.sat_decode_iff
#print axioms SemiringGraph.sat_decode_of_bound
-- H8: stabilization
#print axioms SemiringGraph.pigeon
#print axioms SemiringGraph.short_walk
#print axioms SemiringGraph.minPlus_stable
#print axioms SemiringGraph.bool_stable
-- H10: static costs
#print axioms SemiringGraph.dotC_eq
#print axioms SemiringGraph.vmulC_eq
#print axioms SemiringGraph.kstepC_eq
#print axioms SemiringGraph.mmulC_eq
#print axioms SemiringGraph.mpowC_eq
#print axioms SemiringGraph.vmulCoo_count
#print axioms SemiringGraph.vmulCsr_count
#print axioms SemiringGraph.bfJacobiC_eq
#print axioms SemiringGraph.prediction_counts
-- Negative controls
#print axioms SemiringGraph.Controls.wrap_breaks
#print axioms SemiringGraph.Controls.wrap_not_lawful
#print axioms SemiringGraph.Controls.saturation_beyond_bound
#print axioms SemiringGraph.Controls.xor_loses_reachability
#print axioms SemiringGraph.Controls.diamond_path
#print axioms SemiringGraph.Controls.bad_zero
#print axioms SemiringGraph.Controls.bad_zero_no_walk
#print axioms SemiringGraph.Controls.out_of_range_edge
#print axioms SemiringGraph.Controls.inPlace_not_edge_bound
#print axioms SemiringGraph.Controls.repeated_dropped
