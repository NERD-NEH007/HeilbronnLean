"""HeilbronnLean: check the `#print axioms` output of the library's audit files against one expected table.
The audit files are StressBound/AxiomAudit.lean, F9/AxiomAudit.lean, F9/AxiomAuditRelease.lean and F9/BridgeAudit.lean,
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
