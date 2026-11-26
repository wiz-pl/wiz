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
mkdir -p .scratch
# The build STREAMS to its log: capturing it into a variable (`out=$(…)`) showed nothing for
# a twenty-minute build — it looked hung, and a failure printed only its last 20 lines with
# the first error long gone. `.scratch/build.log` holds all of it, the tail is printed here.
lake build wiz grail genSelfhostTables tests > .scratch/build.log 2>&1
rc=$?
tail -20 .scratch/build.log; echo "build rc=$rc (full log: .scratch/build.log)"
[ "$rc" -ne 0 ] && { tail -25 .scratch/build.log; exit "$rc"; }
./.lake/build/bin/genSelfhostTables > .scratch/gen.log 2>&1
rc=$?
tail -3 .scratch/gen.log; echo "gen rc=$rc (full log: .scratch/gen.log)"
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
