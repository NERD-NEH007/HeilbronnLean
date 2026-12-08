"""StressBound: check that the four released statements are the pinned ones, word for word.
For each name, the statement is the text from `theorem NAME` up to the first `:=` after it, with all whitespace
collapsed. Exit 0 only if all four are found in both files and are identical. Used by the CI workflow and by the README's
build steps.
  python3 -I ci/stmt_diff_stressbound.py PIN_FILE RELEASE_FILE
"""
import re
import sys

NAMES = ('identity_stresses', 'maxwell_bound', 'maxwell_attained', 'stresses_affine_invariant')


def statements(path):
    text = open(path, encoding='utf-8').read()
    out = {}
    for name in NAMES:
        m = re.search(r'\btheorem\s+' + re.escape(name) + r'\b', text)
        if not m:
            continue
        end = text.find(':=', m.start())
        if end < 0:
            continue
        out[name] = ' '.join(text[m.start():end].split())
    return out


def main(pin, rel):
    a, b = statements(pin), statements(rel)
    bad = 0
    for name in NAMES:
        ok = name in a and name in b and a[name] == b[name]
        print('%-28s %s' % (name, 'IDENTICAL' if ok else 'DIFFERS OR MISSING'))
        if not ok:
            bad = 1
            print('  pin:     %s' % a.get(name))
            print('  release: %s' % b.get(name))
    print('STATEMENT DIFF', 'FAIL' if bad else 'OK: 4/4 released statements identical to the pin')
    return bad


if __name__ == '__main__':
    sys.exit(main(sys.argv[1], sys.argv[2]))
