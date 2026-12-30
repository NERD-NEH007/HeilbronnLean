/-
ComplexWindow/AxiomAudit.lean: the axioms of the released theorems, of the further theorems in Proof.lean, and of the examples in
Nonvacuous.lean. Expected for each: at most [propext, Classical.choice, Quot.sound].
-/
import ComplexWindow.Nonvacuous

#check @ComplexWindow.Release.window_lower
#check @ComplexWindow.Release.window_upper
#check @ComplexWindow.Release.exponents
#print axioms ComplexWindow.Release.window_lower
#print axioms ComplexWindow.Release.window_upper
#print axioms ComplexWindow.Release.exponents
#print axioms ComplexWindow.Proof.cast_pos
#print axioms ComplexWindow.Proof.one_le_cast
#print axioms ComplexWindow.Proof.rpow_neg_mono
#print axioms ComplexWindow.Proof.rpow_neg_sq
#print axioms ComplexWindow.Proof.M_le_one
#print axioms ComplexWindow.Proof.lower_transfer
#print axioms ComplexWindow.Proof.extend_to_three
#print axioms ComplexWindow.Proof.upper_transfer
#print axioms ComplexWindow.Proof.lower_transfer_back
#print axioms ComplexWindow.Proof.upper_transfer_back
#print axioms ComplexWindow.Proof.lower_iff
#print axioms ComplexWindow.Proof.upper_iff
#print axioms ComplexWindow.Proof.window_lower
#print axioms ComplexWindow.Proof.window_upper
#print axioms ComplexWindow.Proof.exponents
#print axioms ComplexWindow.Proof.lowerD_iff
#print axioms ComplexWindow.Proof.upperD_iff
#print axioms ComplexWindow.Nonvacuous.lowerD_shape
#print axioms ComplexWindow.Nonvacuous.upperD_shape
#print axioms ComplexWindow.Nonvacuous.LowerExp.mono
#print axioms ComplexWindow.Nonvacuous.UpperExp.anti
#print axioms ComplexWindow.Nonvacuous.upper_le_lower
#print axioms ComplexWindow.Nonvacuous.D_ge_three
#print axioms ComplexWindow.Nonvacuous.D_le_half
#print axioms ComplexWindow.Nonvacuous.lowerD_large
#print axioms ComplexWindow.Nonvacuous.upperD_large
#print axioms ComplexWindow.Nonvacuous.lower_three
#print axioms ComplexWindow.Nonvacuous.upper_half
#print axioms ComplexWindow.Nonvacuous.unconditional_window
#print axioms ComplexWindow.Nonvacuous.window_upper_large
#print axioms ComplexWindow.Nonvacuous.window_lower_large
#print axioms ComplexWindow.Nonvacuous.half_le_of_lower
#print axioms ComplexWindow.Nonvacuous.le_three_of_upper
#print axioms ComplexWindow.Nonvacuous.pinned_pair_in_order
#print axioms ComplexWindow.Nonvacuous.exchanged_pair_fails
#print axioms ComplexWindow.Nonvacuous.window_in_order
#print axioms ComplexWindow.Nonvacuous.shape_model
#print axioms ComplexWindow.Nonvacuous.upper_rule_exact
#print axioms ComplexWindow.Nonvacuous.lower_rule_exact
