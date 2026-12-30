/-
Normalization/AxiomAudit.lean: the axioms of the released theorems, of the further theorems in Proof.lean, and of the examples in
Nonvacuous.lean. Expected for each: at most [propext, Classical.choice, Quot.sound].
-/
import Normalization.Nonvacuous

#check @Normalization.Release.det_gram_pos
#check @Normalization.Release.exists_sqrt
#check @Normalization.Release.parseval
#check @Normalization.Release.minor_sq
#print axioms Normalization.Release.det_gram_pos
#print axioms Normalization.Release.exists_sqrt
#print axioms Normalization.Release.parseval
#print axioms Normalization.Release.minor_sq
#print axioms Normalization.Proof.isUnit_of_rank
#print axioms Normalization.Proof.gram_posDef
#print axioms Normalization.Proof.det_gram_pos
#print axioms Normalization.Proof.isUnit_det_gram
#print axioms Normalization.Proof.exists_sqrt
#print axioms Normalization.Proof.sqrt_unique
#print axioms Normalization.Proof.parseval
#print axioms Normalization.Proof.submatrix_mul_id
#print axioms Normalization.Proof.minor_sq_general
#print axioms Normalization.Proof.minor_sq
#print axioms Normalization.Nonvacuous.three_le_of_rank
#print axioms Normalization.Nonvacuous.rank_of_gram
#print axioms Normalization.Nonvacuous.pad_gram
#print axioms Normalization.Nonvacuous.rank_three_iff
#print axioms Normalization.Nonvacuous.bundle
#print axioms Normalization.Nonvacuous.gram_U4
#print axioms Normalization.Nonvacuous.det_gram_U4
#print axioms Normalization.Nonvacuous.rank_U4
#print axioms Normalization.Nonvacuous.S4_herm
#print axioms Normalization.Nonvacuous.T4_herm
#print axioms Normalization.Nonvacuous.S4_sq
#print axioms Normalization.Nonvacuous.T4_sq
#print axioms Normalization.Nonvacuous.U4_not_parseval
#print axioms Normalization.Nonvacuous.S4_parseval
#print axioms Normalization.Nonvacuous.T4_parseval
#print axioms Normalization.Nonvacuous.T4_ne_S4
#print axioms Normalization.Nonvacuous.minor_U4
#print axioms Normalization.Nonvacuous.minor_S4
#print axioms Normalization.Nonvacuous.P_gram
#print axioms Normalization.Nonvacuous.P_det
#print axioms Normalization.Nonvacuous.P_rank
#print axioms Normalization.Nonvacuous.P_inv
#print axioms Normalization.Nonvacuous.det_gram_pos_rank_two_fails
#print axioms Normalization.Nonvacuous.exists_sqrt_rank_two_fails
#print axioms Normalization.Nonvacuous.parseval_rank_two_fails
#print axioms Normalization.Nonvacuous.parseval_not_hermitian_fails
