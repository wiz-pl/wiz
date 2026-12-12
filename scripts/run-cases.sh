#!/usr/bin/env bash
# Run cases of one group by index on a clean checkout (`heavy --rsync`):
#   scripts/run-cases.sh hdl 3 7       # a range
#   scripts/run-cases.sh hdl 3,7,10    # a list
# Each case's log is kept; the whole set is streamed at the end so a failure's
# `expected/got` lists reach the controller (the node checkout is detached).
set -u
group="${1:?usage: scripts/run-cases.sh <group> <first[-last]|list>}"
first="${2:?usage: scripts/run-cases.sh <group> <first[-last]|list>}"
last="${3:-}"
cd "$(dirname "$0")/.." || exit 2
mkdir -p .scratch
lake build wiz tests > .scratch/build-cases.log 2>&1
rc=$?
echo "build rc=$rc (full log: .scratch/build-cases.log)"
if [ "$rc" -ne 0 ]; then
  grep -n -A3 'error:' .scratch/build-cases.log | head -12 | cut -c1-160
  exit 1
fi
if [ -n "$last" ]; then
  indices=$(seq "$first" "$last")
else
  indices=$(printf '%s' "$first" | tr ',' ' ')
fi
fail=0
for i in $indices; do
  log=".scratch/case-$group-$i.log"
  timeout "${CASE_TIMEOUT:-2400}" ./.lake/build/bin/tests "=$group#$i" > "$log" 2>&1
  rc=$?
  # the tests binary exits 3 for a case that declares itself skipped (`Tests.skip`, a
  # documented gap or a slow case behind an env): that is neither a pass nor a failure.
  [ "$rc" -ne 0 ] && [ "$rc" -ne 3 ] && fail=1
  # the suite prints a declared skip as `⊘ name … (skipped)` and counts it apart; the
  # per-case `--run` path exits 3. Both are skips, not passes and not failures.
  skip=$(grep -ac '⊘' "$log")
  echo "case $group#$i rc=$rc pass=$(grep -ac '✓' "$log") fail=$(grep -ac '✗' "$log") skip=$skip"
  if [ "$rc" -eq 3 ] || [ "$skip" -ne 0 ]; then
    grep -a -m1 'skipped\|SKIPPED' "$log" | cut -c1-150
  else
    grep -a -m1 -A10 '✗' "$log" | cut -c1-150
  fi
done
echo "=== logs begin ==="
cat .scratch/case-$group-*.log
echo "=== logs end ==="
exit "$fail"
