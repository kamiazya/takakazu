import Float32ModelBridge

-- Proven for every input.
#print axioms Float32ModelBridge.bits_toModel
#print axioms Float32ModelBridge.pack_roundWithAccuracy_exact
#print axioms Float32ModelBridge.pack_round
#print axioms Float32ModelBridge.ofRat_self
#print axioms Float32ModelBridge.unpacked_sub_eq_add_neg
#print axioms Float32ModelBridge.add_bridge
#print axioms Float32ModelBridge.sub_bridge
#print axioms Float32ModelBridge.mul_bridge
#print axioms Float32ModelBridge.neg_bridge
#print axioms Float32ModelBridge.ofUInt32_bridge
#print axioms Float32ModelBridge.fma_bridge
-- Proven for every input of a class.
#print axioms Float32ModelBridge.div_bridge_special
#print axioms Float32ModelBridge.sqrt_bridge_special
-- Proven for the listed inputs only (decide +kernel).
#print axioms Float32ModelBridge.div_special
#print axioms Float32ModelBridge.div_randomLiteral
#print axioms Float32ModelBridge.sqrt_samples
#print axioms Float32ModelBridge.fma_special_slice
#print axioms Float32ModelBridge.lt_le_special
#print axioms Float32ModelBridge.toU32_samples
-- Witnesses of the differences.
#print axioms Float32ModelBridge.neg_nan_witness
#print axioms Float32ModelBridge.nan_payload_witness
#print axioms Float32ModelBridge.toU32_witness
#print axioms Float32ModelBridge.ofBits_witness
