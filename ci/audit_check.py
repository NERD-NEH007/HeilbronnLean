"""HeilbronnLean: check the `#print axioms` output of the library's audit files against one expected table.
The audit files are StressBound/AxiomAudit.lean, F9/AxiomAudit.lean, F9/AxiomAuditRelease.lean, F9/BridgeAudit.lean,
FiveTri/AxiomAudit.lean, Pentagon8/AxiomAudit.lean, Tetra67/AxiomAudit.lean, Disk10/AxiomAudit.lean, Disk7/AxiomAudit.lean,
Disk8/AxiomAudit.lean and F11/AxiomAudit.lean,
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
