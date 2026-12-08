#!/bin/bash
# HeilbronnLean: check a clean `lake build` log (used by the CI workflow and by the README's build steps).
#   COVERAGE: every module in MODULES has a "Built <m>" line;
#   ERRORS:   no "error:" line;
#   SORRY:    "declaration uses `sorry`" only in the pinned statements and in the third-party challenge file, with
#             exactly the expected count in each (StressBound/Statement.lean 4, F9/Statement.lean 4,
#             F9/Challenge/HeilbronnChallenge.lean 29), and in no other file;
#   WARNINGS: no other "warning:" line anywhere.
#   bash ci/check_build.sh BUILD_LOG MODULES
set -euo pipefail
BUILD=$1; MODS=$2
missing=0
for m in $(cat "$MODS"); do
  grep -qE "Built $m( |$)" "$BUILD" || { echo "COVERAGE FAIL: no 'Built $m' line"; missing=1; }
done
[ "$missing" = 0 ] || exit 1
echo "COVERAGE OK: $(wc -l < "$MODS") modules built in this run"
if grep -qE "(^|[^a-z])error:" "$BUILD"; then echo "ERROR LINES FOUND"; grep -E "(^|[^a-z])error:" "$BUILD" | head; exit 1; fi
bad=0
for spec in StressBound/Statement.lean:4 F9/Statement.lean:4 F9/Challenge/HeilbronnChallenge.lean:29; do
  f=${spec%:*}; want=${spec##*:}
  got=$(grep 'declaration uses `sorry`' "$BUILD" | grep -c "warning: $f:" || true)
  echo "sorry warnings in $f: $got (expected $want)"
  [ "$got" = "$want" ] || bad=1
done
total=$(grep -c 'declaration uses `sorry`' "$BUILD" || true)
echo "sorry warnings in total: $total (expected 37)"
[ "$total" = 37 ] || bad=1
[ "$bad" = 0 ] || { echo "SORRY CHECK FAIL"; exit 1; }
echo "SORRY CHECK OK"
other=$(grep -E '(^|[^a-z])warning:' "$BUILD" | grep -vc 'declaration uses `sorry`' || true)
echo "other warnings: $other"
[ "$other" = 0 ] || { grep -E '(^|[^a-z])warning:' "$BUILD" | grep -v 'declaration uses `sorry`' | head; echo "WARNING CHECK FAIL"; exit 1; }
echo "WARNING CHECK OK"
echo "CHECK OK"
