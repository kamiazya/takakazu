import ShapeIndexedMatmul
import Evidentc.Ir.IndexedLower

/-!
The axioms of the theorems of this experiment, one report for each; check.sh checks them
with scripts/check-axioms.py.
-/

#print axioms ShapeIndexedMatmul.sum_zero
#print axioms ShapeIndexedMatmul.sum_add
#print axioms ShapeIndexedMatmul.mul_sum
#print axioms ShapeIndexedMatmul.sum_mul
#print axioms ShapeIndexedMatmul.sum_comm
#print axioms ShapeIndexedMatmul.sum_ite_eq
#print axioms ShapeIndexedMatmul.sum_eq_foldr
#print axioms ShapeIndexedMatmul.Matrix.mul_apply
#print axioms ShapeIndexedMatmul.Matrix.one_apply
#print axioms ShapeIndexedMatmul.Matrix.mul_assoc
#print axioms ShapeIndexedMatmul.Matrix.one_mul
#print axioms ShapeIndexedMatmul.Matrix.mul_one
#print axioms ShapeIndexedMatmul.Matrix.getD_fin
#print axioms ShapeIndexedMatmul.Matrix.flat_length
#print axioms ShapeIndexedMatmul.Matrix.getElem?_flat
#print axioms ShapeIndexedMatmul.Matrix.ofFlat_flat
#print axioms ShapeIndexedMatmul.Matrix.flat_ofFlat
#print axioms ShapeIndexedMatmul.names_nodup_max
#print axioms ShapeIndexedMatmul.names_nodup
#print axioms ShapeIndexedMatmul.lookup_loaded
#print axioms ShapeIndexedMatmul.exec_loads
#print axioms ShapeIndexedMatmul.sumExpr_eval
#print axioms ShapeIndexedMatmul.cell_eval
#print axioms ShapeIndexedMatmul.exec_stores
#print axioms ShapeIndexedMatmul.kernel_runWith
#print axioms ShapeIndexedMatmul.flatProduct_flat
#print axioms ShapeIndexedMatmul.kernel_runWith_flat
#print axioms ShapeIndexedMatmul.kernelOf?_ok_iff
#print axioms ShapeIndexedMatmul.kernelOf?_eq
#print axioms ShapeIndexedMatmul.shipped_checked
#print axioms ShapeIndexedMatmul.kernelRust_run
#print axioms ShapeIndexedMatmul.kernelWgsl_run
#print axioms ShapeIndexedMatmul.mul_not_comm
#print axioms ShapeIndexedMatmul.product_wraps
#print axioms ShapeIndexedMatmul.column_major_differs
#print axioms ShapeIndexedMatmul.kernel_example
#print axioms ShapeIndexedMatmul.kernel_wrong_length
#print axioms ShapeIndexedMatmul.mismatch_refused
#print axioms ShapeIndexedMatmul.empty_shapes_refused
#print axioms Evidentc.Ir.IndexedProgram.toRust?_run
#print axioms Evidentc.Ir.IndexedProgram.toWgsl?_run
#print axioms Evidentc.Ir.IndexedProgram.toWgsl?_noConstArith
