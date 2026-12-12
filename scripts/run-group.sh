#!/usr/bin/env bash
# Run one case group on a clean checkout (`heavy --rsync` copies the submitted sha, so
# .lake is empty and the group's log must come back through stdout). Extra arguments go
# to the test binary (`--allow-missing-deps` for a node without yosys/iverilog).
#   scripts/run-group.sh hdl --allow-missing-deps
set -u
group="${1:?usage: scripts/run-group.sh <group> [tests args…]}"
shift
cd "$(dirname "$0")/.." || exit 2
mkdir -p .scratch
log=".scratch/group-$(printf '%s' "$group" | tr ' :' '__').log"
lake build wiz tests > .scratch/build-group.log 2>&1
rc=$?
echo "build rc=$rc (full log: .scratch/build-group.log)"
if [ "$rc" -ne 0 ]; then
  grep -n -A3 'error:' .scratch/build-group.log | head -16 | cut -c1-160
  exit 1
fi
t0=$(date +%s)
./.lake/build/bin/tests "=$group" "$@" > "$log" 2>&1
grc=$?
echo "group $group rc=$grc wall=$(( $(date +%s) - t0 ))s pass=$(grep -ac '✓' "$log") fail=$(grep -ac '✗' "$log")"
echo "=== log begins ==="
cat "$log"
echo "=== log ends ==="
exit "$grc"
