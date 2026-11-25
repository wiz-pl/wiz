#!/usr/bin/env bash
# The property the fix must establish: a program with NO `-I` root still resolves
# `Prelude`, run from a directory that is not a checkout (the harness uses /tmp).
set -uo pipefail
cd "$1" || exit 2
out=$(lake build wiz tests genSelfhostTables 2>&1); rc=$?
echo "build rc=$rc"; [ "$rc" -ne 0 ] && { printf '%s\n' "$out" | tail -20; exit "$rc"; }
./.lake/build/bin/genSelfhostTables >/dev/null 2>&1; echo "gen rc=$?"
ck=$(ls .grail/bin/selfhost-checker 2>/dev/null)
echo "checker: ${ck:-none}"
d=$(mktemp -d /tmp/libfallback.XXXXXX)
printf 'import Prelude\n\ndef main : Nat := Nat.add 20 22\n' > "$d/input.wiz"
( cd "$d" && "$1/$ck" 2>&1 | head -4 | cut -c1-150 )
echo "--- run from an unrelated cwd, no -I root: above must NOT say 'cannot find module Prelude'"
