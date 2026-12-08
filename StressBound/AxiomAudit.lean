/-
StressBound/AxiomAudit.lean: the axioms of the four released theorems and of the two statement sanity checks.
Required: exactly [propext, Classical.choice, Quot.sound]; no sorryAx, no ofReduceBool, no trustCompiler.
The last four lines are the audit's built-in check: the PINNED names still carry StressBound/Statement.lean's own sorry
and must show sorryAx.
-/
import StressBound.Release
import StressBound.StatementChecks

#print axioms StressBound.Release.identity_stresses
#print axioms StressBound.Release.maxwell_bound
#print axioms StressBound.Release.maxwell_attained
#print axioms StressBound.Release.stresses_affine_invariant
#print axioms StressBound.D_eq
#print axioms StressBound.D_expand
#print axioms StressBound.identity_stresses
#print axioms StressBound.maxwell_bound
#print axioms StressBound.maxwell_attained
#print axioms StressBound.stresses_affine_invariant
