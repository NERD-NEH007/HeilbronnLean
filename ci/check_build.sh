#!/bin/bash
# HeilbronnLean: check a clean `lake build` log (used by the CI workflow and by the README's build steps).
#   COVERAGE: every module in MODULES has a "Built <m>" line;
#   ERRORS:   no "error:" line;
#   SORRY:    "declaration uses `sorry`" only in the pinned statements and in the third-party challenge file, with
#             exactly the expected count in each (StressBound/Statement.lean 4, F9/Statement.lean 4,
#             F9/Challenge/HeilbronnChallenge.lean 29, Disk10/Statement.lean 1, Disk7/Statement.lean 1,
#             Disk8/Statement.lean 1, F11/Statement.lean 2, and the Statement.lean of each new 1.3.0 folder:
#             AreaShare/Statement.lean 12, ComplexTriangle/Statement.lean 9, ComplexWindow/Statement.lean 3, Encoding/Statement.lean 6, ExactShare/Statement.lean 7, GaleOdd/Statement.lean 4, Normalization/Statement.lean 4, PlaneLattice/Statement.lean 8, SymmetryLoss/Statement.lean 7), and in no other file;
#   WARNINGS: the build has a few known linter warnings (FiveTri/Basic.lean: one unused variable; Pentagon8/Sig.lean:
#             four unused simp arguments). The exact counts of all warnings per (file, message), the `sorry`
#             warnings included, are pinned in ci/warning_baseline.tsv; the warnings of this log (ci/warnings_of.sh)
#             must equal that baseline exactly. Any new or extra warning fails.
#   bash ci/check_build.sh BUILD_LOG MODULES
set -euo pipefail
BUILD=$1; MODS=$2
D=$(cd "$(dirname "$0")" && pwd)
missing=0
for m in $(cat "$MODS"); do
  grep -qE "Built $m( |$)" "$BUILD" || { echo "COVERAGE FAIL: no 'Built $m' line"; missing=1; }
done
[ "$missing" = 0 ] || exit 1
echo "COVERAGE OK: $(wc -l < "$MODS") modules built in this run"
if grep -qE "(^|[^a-z])error:" "$BUILD"; then echo "ERROR LINES FOUND"; grep -E "(^|[^a-z])error:" "$BUILD" | head; exit 1; fi
bad=0
for spec in StressBound/Statement.lean:4 F9/Statement.lean:4 F9/Challenge/HeilbronnChallenge.lean:29 Disk10/Statement.lean:1 Disk7/Statement.lean:1 Disk8/Statement.lean:1 F11/Statement.lean:2 AreaShare/Statement.lean:12 ComplexTriangle/Statement.lean:9 ComplexWindow/Statement.lean:3 Encoding/Statement.lean:6 ExactShare/Statement.lean:7 GaleOdd/Statement.lean:4 Normalization/Statement.lean:4 PlaneLattice/Statement.lean:8 SymmetryLoss/Statement.lean:7; do
  f=${spec%:*}; want=${spec##*:}
  got=$(grep 'declaration uses `sorry`' "$BUILD" | grep -c "warning: $f:" || true)
  echo "sorry warnings in $f: $got (expected $want)"
  [ "$got" = "$want" ] || bad=1
done
total=$(grep -c 'declaration uses `sorry`' "$BUILD" || true)
echo "sorry warnings in total: $total (expected 102)"
[ "$total" = 102 ] || bad=1
[ "$bad" = 0 ] || { echo "SORRY CHECK FAIL"; exit 1; }
echo "SORRY CHECK OK"
if ! diff <(grep -v '^#' "$D/warning_baseline.tsv") <(bash "$D/warnings_of.sh" "$BUILD"); then
  echo "WARNING CHECK FAIL: the warnings differ from ci/warning_baseline.tsv (lines '<' baseline, '>' this build)"
  exit 1
fi
n=$(grep -v '^#' "$D/warning_baseline.tsv" | awk -F'\t' '{s += $1} END {print s}')
k=$(grep -vc '^#' "$D/warning_baseline.tsv")
echo "warning lines: $n in $k distinct (file, message) keys, exactly the pinned baseline"
echo "WARNING CHECK OK"
echo "CHECK OK"
