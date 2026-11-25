#!/usr/bin/env bash
# The property the fix must establish: a program with NO `-I` root still resolves
# `Prelude`, run from a directory that is not a checkout (the harness uses /tmp).
#
# The build is STREAMED, not captured. Six times today a `$()` capture made a working
# build look identical to a dead one, because it prints nothing until it finishes; the
# symptom is an empty log for an hour.
set -uo pipefail
cd "$1" || exit 2

lake build wiz tests genSelfhostTables 2>&1 | tail -40
rc=${PIPESTATUS[0]}
echo "build rc=$rc"
[ "$rc" -ne 0 ] && exit "$rc"

./.lake/build/bin/genSelfhostTables >/dev/null 2>&1
echo "gen rc=$?"

ck=$(ls .grail/bin/selfhost-checker 2>/dev/null)
echo "checker: ${ck:-none}"
[ -z "$ck" ] && { echo "no checker binary: build it first"; exit 2; }

# A directory that is NOT a checkout, which is how the harness runs the checker.
d=$(mktemp -d /tmp/libfallback.XXXXXX)
printf 'import Prelude\n\ndef main : Nat := Nat.add 20 22\n' > "$d/input.wiz"
echo "--- running in $d with no -I root"
( cd "$d" && "$1/$ck" 2>&1 | head -6 | cut -c1-150 )
echo "--- the lines above must NOT contain 'cannot find module Prelude'"
