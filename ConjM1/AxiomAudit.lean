/-
ConjM1/AxiomAudit.lean: the axioms of the four released theorems and of the two statement sanity checks.
Required: exactly [propext, Classical.choice, Quot.sound]; no sorryAx, no ofReduceBool, no trustCompiler.
The last four lines are the audit's built-in check: the PINNED names still carry ConjM1/Statement.lean's own sorry
and must show sorryAx.
-/
import ConjM1.Release
import ConjM1.StatementChecks

#print axioms ConjM1.Release.identity_stresses
#print axioms ConjM1.Release.maxwell_bound
#print axioms ConjM1.Release.maxwell_attained
#print axioms ConjM1.Release.stresses_affine_invariant
#print axioms ConjM1.D_eq
#print axioms ConjM1.D_expand
#print axioms ConjM1.identity_stresses
#print axioms ConjM1.maxwell_bound
#print axioms ConjM1.maxwell_attained
#print axioms ConjM1.stresses_affine_invariant
