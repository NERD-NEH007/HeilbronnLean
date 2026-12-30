/-
Encoding/AxiomAudit.lean: the axioms of the released theorems, of the two sharper versions in Proof.lean, and of the examples in
Nonvacuous.lean. Expected for each: at most [propext, Classical.choice, Quot.sound].
-/
import Encoding.Nonvacuous

#check @Encoding.Release.encoding
#check @Encoding.Release.both_repeat_iff
#check @Encoding.Release.exists_noncube
#check @Encoding.Release.exists_labels
#check @Encoding.Release.gaussian_quotient
#check @Encoding.Release.small_representative
#check @Encoding.Proof.exists_labels_seven
#check @Encoding.Proof.small_representative_half
#print axioms Encoding.Release.encoding
#print axioms Encoding.Release.both_repeat_iff
#print axioms Encoding.Release.exists_noncube
#print axioms Encoding.Release.exists_labels
#print axioms Encoding.Release.gaussian_quotient
#print axioms Encoding.Release.small_representative
#print axioms Encoding.Proof.exists_labels_seven
#print axioms Encoding.Proof.small_representative_half
#print axioms Encoding.Nonvacuous.encoding_bundle
#print axioms Encoding.Nonvacuous.encoding_bundle_seven
#print axioms Encoding.Nonvacuous.both_repeat_true
#print axioms Encoding.Nonvacuous.both_repeat_false
#print axioms Encoding.Nonvacuous.noncube_bundle
#print axioms Encoding.Nonvacuous.labels_bundle
#print axioms Encoding.Nonvacuous.quotient_bundle
#print axioms Encoding.Nonvacuous.all_together
#print axioms Encoding.Nonvacuous.small_bundle
#print axioms Encoding.Nonvacuous.small_needs_dvd
