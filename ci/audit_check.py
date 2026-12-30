"""HeilbronnLean: check the `#print axioms` output of the library's audit files against one expected table.
The audit files are StressBound/AxiomAudit.lean, F9/AxiomAudit.lean, F9/AxiomAuditRelease.lean, F9/BridgeAudit.lean,
FiveTri/AxiomAudit.lean, Pentagon8/AxiomAudit.lean, Tetra67/AxiomAudit.lean, Disk10/AxiomAudit.lean, Disk7/AxiomAudit.lean,
Disk8/AxiomAudit.lean, F11/AxiomAudit.lean,
AreaShare/AxiomAudit.lean, ExactShare/AxiomAudit.lean, SymmetryLoss/AxiomAudit.lean, Encoding/AxiomAudit.lean, ComplexTriangle/AxiomAudit.lean, Normalization/AxiomAudit.lean, ComplexWindow/AxiomAudit.lean, PlaneLattice/AxiomAudit.lean, and GaleOdd/AxiomAudit.lean,
elaborated with `lake env lean` into one log. Exit 0 only if every expected name is printed with the expected axioms
(every time it is printed), nothing unexpected is printed, and no ofReduceBool / trustCompiler appears.
  exact:  exactly the three standard axioms;
  subset: a subset of them;
  has:    must include sorryAx (a pinned statement keeps its own `sorry`: the audit's built-in check).
  python3 -I ci/audit_check.py LOG
"""
import re
import sys

STD = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECT = {}
# StressBound: Section 2 (Theorems 2.1-2.2) of "The smallest triangles at a Heilbronn optimum: a stress bound and a
# rank conjecture" (10.5281/zenodo.24961371).
for _n in ('StressBound.Release.identity_stresses', 'StressBound.Release.maxwell_bound', 'StressBound.Release.maxwell_attained',
           'StressBound.Release.stresses_affine_invariant', 'StressBound.D_eq', 'StressBound.D_expand'):
    EXPECT[_n] = ('exact', STD)
for _p in ('identity_stresses', 'maxwell_bound', 'maxwell_attained', 'stresses_affine_invariant'):
    EXPECT['StressBound.' + _p] = ('has', 'sorryAx')
# F9: the F_9 lower bound (the upper bound, the value and uniqueness are pinned statements, not proved).
EXPECT.update({
    'F9.Solution.heilbronn_convex_nine_attained': ('exact', STD),
    'F9.P9L_root_existsUnique': ('subset', STD),
    'F9.P9_root_existsUnique': ('subset', STD),
    'F9.v9_nonneg_le_one': ('subset', STD),
    'F9.Release.heilbronn_convex_nine_attained': ('exact', STD),
    'F9.Release.heilbronn_convex_nine_upper_bound': ('has', 'sorryAx'),
    'F9.Release.heilbronn_convex_nine': ('has', 'sorryAx'),
    'F9.Release.heilbronn_convex_nine_unique': ('has', 'sorryAx'),
    'bridge_affineEquivalent': ('subset', STD),
})
# Disk10: attainment only (the regular nonagon plus its center attains 2 sin(pi/9)^2 sin(2 pi/9)); the upper bound and
# the equality class are not formalized.
EXPECT.update({
    'Disk10.Release.disk_ten_attained': ('exact', STD),
    'Disk10.inDisk_W': ('exact', STD),
    'Disk10.leastArea_W': ('exact', STD),
    'Disk10.disk_ten_attained': ('has', 'sorryAx'),
})
# Disk7, Disk8: attainment only (the regular heptagon; the heptagon plus its center). F11: the Cantrell configuration
# is admissible and gives the lower bound 2/47 <= h_convex 11. Upper bounds are not formalized.
EXPECT.update({
    'Disk7.Release.disk_seven_attained': ('exact', STD),
    'Disk7.inDisk_W': ('exact', STD),
    'Disk7.leastArea_W': ('exact', STD),
    'Disk7.disk_seven_attained': ('has', 'sorryAx'),
    'Disk8.Release.disk_eight_attained': ('exact', STD),
    'Disk8.inDisk_W': ('exact', STD),
    'Disk8.leastArea_W': ('exact', STD),
    'Disk8.disk_eight_attained': ('has', 'sorryAx'),
    'F11.Release.cantrell_admissible': ('exact', STD),
    'F11.Release.cantrell_eleven': ('exact', STD),
    'F11.volume_pC': ('exact', STD),
    'F11.minTri_pC': ('exact', STD),
    'F11.tri_check': ('exact', STD),
    'F11.cantrell_admissible': ('has', 'sorryAx'),
    'F11.cantrell_eleven': ('has', 'sorryAx'),
})

# FiveTri and Pentagon8: five points in a triangle of area 1 span a triangle of area at most (5 - sqrt 5)/10; the eight-point configuration in the sqrt 13 pentagon of Pentagon8/Statement.lean attains (2 sqrt 13 - 7)/3 of its area. No sorry anywhere.
for _n in ('FiveTri.Release.five_in_triangle', 'FiveTri.five_in_triangle_proof', 'FiveTri.core', 'FiveTri.pent', 'FiveTri.gp3', 'FiveTri.S5_le', 'FiveTri.S4_le', 'FiveTri.sig_le', 'FiveTri.bary', 'Pentagon8.Release.attainment', 'Pentagon8.attainment_proof', 'Pentagon8.minTri_X', 'Pentagon8.volume_K', 'Pentagon8.X_mem', 'Pentagon8.volume_convexHull_strictCCW5'):
    EXPECT[_n] = ('exact', STD)

# Tetra67: six and seven points in the tetrahedron attain 14/135 and 7/108 (attainment only). No sorry anywhere.
for _n in ('Tetra67.Release.six_attainment', 'Tetra67.Release.seven_attainment', 'Tetra67.Release.six_exists', 'Tetra67.Release.seven_exists', 'Tetra67.six_all', 'Tetra67.seven_all', 'Tetra67.six_tie', 'Tetra67.seven_tie', 'Tetra67.volT_eq', 'Tetra67.mem_T', 'Tetra67.sdet_cast'):
    EXPECT[_n] = ('exact', STD)

# New in 1.3.0 (AreaShare, ExactShare, SymmetryLoss, Encoding, ComplexTriangle, Normalization, ComplexWindow, PlaneLattice, GaleOdd):
# the released theorems and the proved helpers printed by each folder's AxiomAudit.lean have exactly the
# standard axioms; the pinned statements keep their own `sorry`.
EXPECT.update({
    'AreaShare.ExactNonvacuous.area_nc6': ('exact', STD),
    'AreaShare.ExactNonvacuous.convex_bundle': ('exact', STD),
    'AreaShare.ExactNonvacuous.ears_bundle': ('exact', STD),
    'AreaShare.ExactNonvacuous.five_bundle': ('exact', STD),
    'AreaShare.ExactNonvacuous.five_nonconvex_bundle': ('exact', STD),
    'AreaShare.ExactNonvacuous.five_value_pos': ('exact', STD),
    'AreaShare.ExactNonvacuous.four_bundle': ('exact', STD),
    'AreaShare.ExactNonvacuous.four_other': ('exact', STD),
    'AreaShare.ExactNonvacuous.hex_exact': ('exact', STD),
    'AreaShare.ExactNonvacuous.hex_next': ('exact', STD),
    'AreaShare.ExactNonvacuous.hex_positive': ('exact', STD),
    'AreaShare.ExactNonvacuous.nonconvex_bundle': ('exact', STD),
    'AreaShare.ExactNonvacuous.nonconvex_feasible': ('exact', STD),
    'AreaShare.ExactNonvacuous.three_bundle': ('exact', STD),
    'AreaShare.ExactNonvacuous.values_pos': ('exact', STD),
    'AreaShare.ExactRelease.C_five': ('exact', STD),
    'AreaShare.ExactRelease.C_four': ('exact', STD),
    'AreaShare.ExactRelease.C_six': ('exact', STD),
    'AreaShare.ExactRelease.C_three': ('exact', STD),
    'AreaShare.ExactRelease.hex_feasible': ('exact', STD),
    'AreaShare.ExactRelease.six_unique': ('exact', STD),
    'AreaShare.ExactRelease.six_upper': ('exact', STD),
    'AreaShare.Nonvacuous.C_pos': ('exact', STD),
    'AreaShare.Nonvacuous.C_three': ('exact', STD),
    'AreaShare.Nonvacuous.average_bundle': ('exact', STD),
    'AreaShare.Nonvacuous.average_bundle_eleven': ('exact', STD),
    'AreaShare.Nonvacuous.card_triples': ('exact', STD),
    'AreaShare.Nonvacuous.collinear_not_feasible': ('exact', STD),
    'AreaShare.Nonvacuous.least_tri': ('subset', STD),
    'AreaShare.Nonvacuous.scatter_nonzero': ('exact', STD),
    'AreaShare.Nonvacuous.sets_nonempty': ('exact', STD),
    'AreaShare.Nonvacuous.totalZ_tri': ('exact', STD),
    'AreaShare.Nonvacuous.z10_next': ('exact', STD),
    'AreaShare.Nonvacuous.z10_share': ('exact', STD),
    'AreaShare.Nonvacuous.z11_next': ('exact', STD),
    'AreaShare.Nonvacuous.z12_next': ('exact', STD),
    'AreaShare.Release.C_eleven': ('exact', STD),
    'AreaShare.Release.C_eq_integer_sup': ('exact', STD),
    'AreaShare.Release.C_ten': ('exact', STD),
    'AreaShare.Release.C_twelve': ('exact', STD),
    'AreaShare.Release.bddAbove_feasible': ('exact', STD),
    'AreaShare.Release.feasible_le_average': ('exact', STD),
    'AreaShare.Release.total_eq_scatter': ('exact', STD),
    'AreaShare.Release.z10_feasible': ('exact', STD),
    'AreaShare.Release.z11_exact': ('exact', STD),
    'AreaShare.Release.z11_feasible': ('exact', STD),
    'AreaShare.Release.z12_exact': ('exact', STD),
    'AreaShare.Release.z12_feasible': ('exact', STD),
    'AreaShare.attained_four': ('exact', STD),
    'AreaShare.attained_six': ('exact', STD),
    'AreaShare.attained_three': ('exact', STD),
    'AreaShare.certs_ok': ('subset', STD),
    'AreaShare.five_bound': ('exact', STD),
    'AreaShare.six_convex': ('exact', STD),
    'AreaShare.six_nonconvex': ('exact', STD),
    'AreaShare.words_cover': ('subset', STD),
    'ComplexTriangle.Nonvacuous.D_antitone_two_fails': ('exact', STD),
    'ComplexTriangle.Nonvacuous.D_pos_two_fails': ('exact', STD),
    'ComplexTriangle.Nonvacuous.D_three_ge': ('exact', STD),
    'ComplexTriangle.Nonvacuous.D_two': ('exact', STD),
    'ComplexTriangle.Nonvacuous.M_ge_four_fails': ('exact', STD),
    'ComplexTriangle.Nonvacuous.M_le_seventeen_fails': ('exact', STD),
    'ComplexTriangle.Nonvacuous.M_lower': ('exact', STD),
    'ComplexTriangle.Nonvacuous.M_three': ('exact', STD),
    'ComplexTriangle.Nonvacuous.M_upper': ('exact', STD),
    'ComplexTriangle.Nonvacuous.bddAbove_two_fails': ('exact', STD),
    'ComplexTriangle.Nonvacuous.elementary_three_fails': ('exact', STD),
    'ComplexTriangle.Nonvacuous.lower_exponent_two_fails': ('exact', STD),
    'ComplexTriangle.Nonvacuous.lower_zero_constant_fails': ('exact', STD),
    'ComplexTriangle.Nonvacuous.upper_exponent_four_fails': ('exact', STD),
    'ComplexTriangle.Release.D_antitone': ('exact', STD),
    'ComplexTriangle.Release.D_le_elementary': ('exact', STD),
    'ComplexTriangle.Release.D_pos': ('exact', STD),
    'ComplexTriangle.Release.M_ge': ('exact', STD),
    'ComplexTriangle.Release.M_ge_of_D_ge': ('exact', STD),
    'ComplexTriangle.Release.M_le': ('exact', STD),
    'ComplexTriangle.Release.M_le_of_D_le': ('exact', STD),
    'ComplexTriangle.Release.minorFloor_bddAbove': ('exact', STD),
    'ComplexTriangle.Release.triangleFloor_bddAbove': ('exact', STD),
    'ComplexWindow.Nonvacuous.D_ge_three': ('exact', STD),
    'ComplexWindow.Nonvacuous.D_le_half': ('exact', STD),
    'ComplexWindow.Nonvacuous.LowerExp.mono': ('exact', STD),
    'ComplexWindow.Nonvacuous.UpperExp.anti': ('exact', STD),
    'ComplexWindow.Nonvacuous.exchanged_pair_fails': ('exact', STD),
    'ComplexWindow.Nonvacuous.half_le_of_lower': ('exact', STD),
    'ComplexWindow.Nonvacuous.le_three_of_upper': ('exact', STD),
    'ComplexWindow.Nonvacuous.lowerD_large': ('exact', STD),
    'ComplexWindow.Nonvacuous.lowerD_shape': ('exact', STD),
    'ComplexWindow.Nonvacuous.lower_rule_exact': ('exact', STD),
    'ComplexWindow.Nonvacuous.lower_three': ('exact', STD),
    'ComplexWindow.Nonvacuous.pinned_pair_in_order': ('exact', STD),
    'ComplexWindow.Nonvacuous.shape_model': ('exact', STD),
    'ComplexWindow.Nonvacuous.unconditional_window': ('exact', STD),
    'ComplexWindow.Nonvacuous.upperD_large': ('exact', STD),
    'ComplexWindow.Nonvacuous.upperD_shape': ('exact', STD),
    'ComplexWindow.Nonvacuous.upper_half': ('exact', STD),
    'ComplexWindow.Nonvacuous.upper_le_lower': ('exact', STD),
    'ComplexWindow.Nonvacuous.upper_rule_exact': ('exact', STD),
    'ComplexWindow.Nonvacuous.window_in_order': ('exact', STD),
    'ComplexWindow.Nonvacuous.window_lower_large': ('exact', STD),
    'ComplexWindow.Nonvacuous.window_upper_large': ('exact', STD),
    'ComplexWindow.Proof.M_le_one': ('exact', STD),
    'ComplexWindow.Proof.cast_pos': ('exact', STD),
    'ComplexWindow.Proof.exponents': ('exact', STD),
    'ComplexWindow.Proof.extend_to_three': ('exact', STD),
    'ComplexWindow.Proof.lowerD_iff': ('exact', STD),
    'ComplexWindow.Proof.lower_iff': ('exact', STD),
    'ComplexWindow.Proof.lower_transfer': ('exact', STD),
    'ComplexWindow.Proof.lower_transfer_back': ('exact', STD),
    'ComplexWindow.Proof.one_le_cast': ('exact', STD),
    'ComplexWindow.Proof.rpow_neg_mono': ('exact', STD),
    'ComplexWindow.Proof.rpow_neg_sq': ('exact', STD),
    'ComplexWindow.Proof.upperD_iff': ('exact', STD),
    'ComplexWindow.Proof.upper_iff': ('exact', STD),
    'ComplexWindow.Proof.upper_transfer': ('exact', STD),
    'ComplexWindow.Proof.upper_transfer_back': ('exact', STD),
    'ComplexWindow.Proof.window_lower': ('exact', STD),
    'ComplexWindow.Proof.window_upper': ('exact', STD),
    'ComplexWindow.Release.exponents': ('exact', STD),
    'ComplexWindow.Release.window_lower': ('exact', STD),
    'ComplexWindow.Release.window_upper': ('exact', STD),
    'Encoding.Nonvacuous.all_together': ('exact', STD),
    'Encoding.Nonvacuous.both_repeat_false': ('exact', STD),
    'Encoding.Nonvacuous.both_repeat_true': ('exact', STD),
    'Encoding.Nonvacuous.encoding_bundle': ('exact', STD),
    'Encoding.Nonvacuous.encoding_bundle_seven': ('exact', STD),
    'Encoding.Nonvacuous.labels_bundle': ('exact', STD),
    'Encoding.Nonvacuous.noncube_bundle': ('exact', STD),
    'Encoding.Nonvacuous.quotient_bundle': ('exact', STD),
    'Encoding.Nonvacuous.small_bundle': ('exact', STD),
    'Encoding.Nonvacuous.small_needs_dvd': ('exact', STD),
    'Encoding.Proof.exists_labels_seven': ('exact', STD),
    'Encoding.Proof.small_representative_half': ('exact', STD),
    'Encoding.Release.both_repeat_iff': ('exact', STD),
    'Encoding.Release.encoding': ('exact', STD),
    'Encoding.Release.exists_labels': ('exact', STD),
    'Encoding.Release.exists_noncube': ('exact', STD),
    'Encoding.Release.gaussian_quotient': ('exact', STD),
    'Encoding.Release.small_representative': ('exact', STD),
    'GaleOdd.Necessity.gm_bound_all': ('exact', STD),
    'GaleOdd.Necessity.gm_bound_needs_ccw': ('exact', STD),
    'GaleOdd.Necessity.least_ear_all': ('exact', STD),
    'GaleOdd.Necessity.least_ear_equality_all': ('exact', STD),
    'GaleOdd.Necessity.least_ear_equality_needs_ccw': ('exact', STD),
    'GaleOdd.Necessity.least_ear_needs_ccw': ('exact', STD),
    'GaleOdd.Release.gm_bound': ('exact', STD),
    'GaleOdd.Release.least_ear': ('exact', STD),
    'GaleOdd.Release.least_ear_equality': ('exact', STD),
    'GaleOdd.Release.regular_attains': ('exact', STD),
    'GaleOdd.gm_bound': ('has', 'sorryAx'),
    'GaleOdd.least_ear': ('has', 'sorryAx'),
    'GaleOdd.least_ear_equality': ('has', 'sorryAx'),
    'GaleOdd.regular_attains': ('has', 'sorryAx'),
    'Normalization.Nonvacuous.P_det': ('exact', STD),
    'Normalization.Nonvacuous.P_gram': ('exact', STD),
    'Normalization.Nonvacuous.P_inv': ('exact', STD),
    'Normalization.Nonvacuous.P_rank': ('exact', STD),
    'Normalization.Nonvacuous.S4_herm': ('exact', STD),
    'Normalization.Nonvacuous.S4_parseval': ('exact', STD),
    'Normalization.Nonvacuous.S4_sq': ('exact', STD),
    'Normalization.Nonvacuous.T4_herm': ('exact', STD),
    'Normalization.Nonvacuous.T4_ne_S4': ('exact', STD),
    'Normalization.Nonvacuous.T4_parseval': ('exact', STD),
    'Normalization.Nonvacuous.T4_sq': ('exact', STD),
    'Normalization.Nonvacuous.U4_not_parseval': ('exact', STD),
    'Normalization.Nonvacuous.bundle': ('exact', STD),
    'Normalization.Nonvacuous.det_gram_U4': ('exact', STD),
    'Normalization.Nonvacuous.det_gram_pos_rank_two_fails': ('exact', STD),
    'Normalization.Nonvacuous.exists_sqrt_rank_two_fails': ('exact', STD),
    'Normalization.Nonvacuous.gram_U4': ('exact', STD),
    'Normalization.Nonvacuous.minor_S4': ('exact', STD),
    'Normalization.Nonvacuous.minor_U4': ('exact', STD),
    'Normalization.Nonvacuous.pad_gram': ('exact', STD),
    'Normalization.Nonvacuous.parseval_not_hermitian_fails': ('exact', STD),
    'Normalization.Nonvacuous.parseval_rank_two_fails': ('exact', STD),
    'Normalization.Nonvacuous.rank_U4': ('exact', STD),
    'Normalization.Nonvacuous.rank_of_gram': ('exact', STD),
    'Normalization.Nonvacuous.rank_three_iff': ('exact', STD),
    'Normalization.Nonvacuous.three_le_of_rank': ('exact', STD),
    'Normalization.Proof.det_gram_pos': ('exact', STD),
    'Normalization.Proof.exists_sqrt': ('exact', STD),
    'Normalization.Proof.gram_posDef': ('exact', STD),
    'Normalization.Proof.isUnit_det_gram': ('exact', STD),
    'Normalization.Proof.isUnit_of_rank': ('exact', STD),
    'Normalization.Proof.minor_sq': ('exact', STD),
    'Normalization.Proof.minor_sq_general': ('exact', STD),
    'Normalization.Proof.parseval': ('exact', STD),
    'Normalization.Proof.sqrt_unique': ('exact', STD),
    'Normalization.Proof.submatrix_mul_id': ('exact', STD),
    'Normalization.Release.det_gram_pos': ('exact', STD),
    'Normalization.Release.exists_sqrt': ('exact', STD),
    'Normalization.Release.minor_sq': ('exact', STD),
    'Normalization.Release.parseval': ('exact', STD),
    'PlaneLattice.Nonvacuous.ball_count_exponent_lowered': ('exact', STD),
    'PlaneLattice.Nonvacuous.ball_count_lower_exponent_raised': ('exact', STD),
    'PlaneLattice.Nonvacuous.constant_ge_sixteen': ('exact', STD),
    'PlaneLattice.Nonvacuous.constant_per_lattice': ('exact', STD),
    'PlaneLattice.Nonvacuous.exponent_sharp': ('exact', STD),
    'PlaneLattice.Nonvacuous.gram_changes_under_scaling': ('exact', STD),
    'PlaneLattice.Nonvacuous.gram_not_always_pos': ('exact', STD),
    'PlaneLattice.Nonvacuous.gram_std_pos': ('exact', STD),
    'PlaneLattice.Nonvacuous.gram_swap_not_neg': ('exact', STD),
    'PlaneLattice.Nonvacuous.infinite_of_degenerate': ('exact', STD),
    'PlaneLattice.Nonvacuous.no_absolute_constant_without_twoShort': ('exact', STD),
    'PlaneLattice.Nonvacuous.not_twoShort_std': ('exact', STD),
    'PlaneLattice.Proof.ball_count_81': ('exact', STD),
    'PlaneLattice.Proof.gram_basis_change': ('exact', STD),
    'PlaneLattice.Proof.gram_le_of_twoShort': ('exact', STD),
    'PlaneLattice.Proof.gram_pos_of_twoShort': ('exact', STD),
    'PlaneLattice.Proof.gram_pt': ('exact', STD),
    'PlaneLattice.Release.ballPts_finite': ('exact', STD),
    'PlaneLattice.Release.ball_count': ('exact', STD),
    'PlaneLattice.Release.ball_count_lower': ('exact', STD),
    'PlaneLattice.Release.gram_add_smul': ('exact', STD),
    'PlaneLattice.Release.gram_nonneg': ('exact', STD),
    'PlaneLattice.Release.gram_pos_iff': ('exact', STD),
    'PlaneLattice.Release.gram_swap': ('exact', STD),
    'PlaneLattice.Release.hypotheses_satisfiable': ('exact', STD),
    'SymmetryLoss.Nonvacuous.C_lower_pos': ('exact', STD),
    'SymmetryLoss.Nonvacuous.C_lower_three': ('exact', STD),
    'SymmetryLoss.Nonvacuous.e9_feasible': ('exact', STD),
    'SymmetryLoss.Nonvacuous.e9_twoOrbits': ('exact', STD),
    'SymmetryLoss.Nonvacuous.large_bundle': ('exact', STD),
    'SymmetryLoss.Nonvacuous.large_bundle_least': ('exact', STD),
    'SymmetryLoss.Nonvacuous.least_v9': ('subset', STD),
    'SymmetryLoss.Nonvacuous.least_w9': ('subset', STD),
    'SymmetryLoss.Nonvacuous.ngon_dbl_pos': ('exact', STD),
    'SymmetryLoss.Nonvacuous.ngon_feasible': ('exact', STD),
    'SymmetryLoss.Nonvacuous.ngon_twoOrbits': ('exact', STD),
    'SymmetryLoss.Nonvacuous.nine_bundle': ('exact', STD),
    'SymmetryLoss.Nonvacuous.threeSix_bundle': ('exact', STD),
    'SymmetryLoss.Nonvacuous.threeSix_near_cap': ('exact', STD),
    'SymmetryLoss.Nonvacuous.toC_ngon': ('exact', STD),
    'SymmetryLoss.Nonvacuous.totalZ_v9': ('exact', STD),
    'SymmetryLoss.Nonvacuous.totalZ_w9': ('exact', STD),
    'SymmetryLoss.Nonvacuous.v9_eq': ('exact', STD),
    'SymmetryLoss.Nonvacuous.w9_eq': ('exact', STD),
    'SymmetryLoss.Nonvacuous.z9_next': ('exact', STD),
    'SymmetryLoss.Nonvacuous.z9_not_twoOrbits': ('exact', STD),
    'SymmetryLoss.Nonvacuous.z9_tie': ('subset', STD),
    'SymmetryLoss.Release.C_lower': ('exact', STD),
    'SymmetryLoss.Release.C_nine': ('exact', STD),
    'SymmetryLoss.Release.nine_upper': ('exact', STD),
    'SymmetryLoss.Release.symmetry_loses_at_nine': ('exact', STD),
    'SymmetryLoss.Release.symmetry_loses_large': ('exact', STD),
    'SymmetryLoss.Release.threeSix_upper': ('exact', STD),
    'SymmetryLoss.Release.z9_feasible': ('exact', STD),
})


def main(path):
    text = open(path, encoding='utf-8', errors='replace').read()
    got = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        got.setdefault(m.group(1), []).append(
            {a.strip() for a in (m.group(2) or '').replace('\n', ' ').split(',') if a.strip()})
    bad = 0
    if re.search(r'ofReduceBool|trustCompiler', text):
        print('AUDIT FAIL: ofReduceBool / trustCompiler printed')
        bad = 1
    for name, (kind, want) in EXPECT.items():
        for s in got.get(name, [None]):
            if s is None:
                ok = False
            elif kind == 'exact':
                ok = s == want
            elif kind == 'subset':
                ok = s <= want
            else:
                ok = want in s
            print('%-48s %-6s %-50s %s' % (name, kind, sorted(s) if s is not None else 'NOT PRINTED',
                                            'OK' if ok else 'FAIL'))
            bad |= not ok
    for name in sorted(set(got) - set(EXPECT)):
        print('AUDIT FAIL: unexpected print %s %s' % (name, got[name]))
        bad = 1
    print('AUDIT', 'FAIL' if bad else 'OK')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
