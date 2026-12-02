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
  [ "$rc" -ne 0 ] && fail=1
  echo "case $group#$i rc=$rc pass=$(grep -ac '✓' "$log") fail=$(grep -ac '✗' "$log")"
  grep -a -m1 -A10 '✗' "$log" | cut -c1-150
done
echo "=== logs begin ==="
cat .scratch/case-$group-*.log
echo "=== logs end ==="
exit "$fail"
