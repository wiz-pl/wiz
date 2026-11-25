#!/usr/bin/env bash
# The group baseline. Its absence is what let eleven builds pass without a comparison:
# train14's gate built the tree and ran the checker, but never the groups.
#
#   build, regenerate the selfhost tables, then each group's own case counts.
#
# `genSelfhostTables` is its OWN target — `lake build wiz grail tests` does not build it,
# which is why an earlier version reported gen rc=127 and silently measured the stale tables.
set -uo pipefail
cd "$1" || exit 2
out=$(lake build wiz grail genSelfhostTables tests 2>&1); rc=$?
printf '%s\n' "$out" | tail -20; echo "build rc=$rc"
[ "$rc" -ne 0 ] && { printf '%s\n' "$out" | tail -25; exit "$rc"; }
out=$(./.lake/build/bin/genSelfhostTables 2>&1); rc=$?
printf '%s\n' "$out" | tail -3; echo "gen rc=$rc"
[ "$rc" -ne 0 ] && exit "$rc"
# Each group writes to its own log AS IT RUNS and is counted from that file. Capturing
# into a shell variable hid everything: a group whose process died produced no output at
# all, so a stall and a crash were indistinguishable.
for g in "parser: commands and syntax" "lexer" "elab" "builtins" "feral" "selfhost"; do
  f=.scratch/group-$(printf '%s' "$g" | tr ' :' '__').log
  printf '=== %s -> %s\n' "$g" "$f"
  ./.lake/build/bin/tests "=$g" > "$f" 2>&1
  rc=$?
  printf 'GROUP %s: pass=%s fail=%s rc=%s\n' "$g" \
    "$(grep -ac '✓' "$f")" "$(grep -ac '✗' "$f")" "$rc"
done
