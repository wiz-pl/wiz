#!/usr/bin/env bash
# The property the fix must establish: a program with NO `-I` root still resolves
# `Prelude`, run from a directory that is not a checkout (the harness uses /tmp).
#
# The program is REBUILT here. `lake build` does not produce `.grail/bin/selfhost-compiler`;
# that comes from `grail build selfhost-compiler`. Two probes reported "cannot find module
# Prelude" from a binary hours older than the fix, so they measured the old code. The
# checker role is that program's `check --plain`.
set -uo pipefail
cd "$1" || exit 2

lake build wiz grail genSelfhostTables 2>&1 | tail -30
rc=${PIPESTATUS[0]}
echo "build rc=$rc"
[ "$rc" -ne 0 ] && exit "$rc"

./.lake/build/bin/genSelfhostTables >/dev/null 2>&1
echo "gen rc=$?"

echo "--- rebuilding the self-hosted compiler (not built by \`lake\`)"
./.lake/build/bin/grail build selfhost-compiler 2>&1 | tail -6
echo "compiler build rc=${PIPESTATUS[0]}"

ck=.grail/bin/selfhost-compiler
ls -la "$ck" 2>/dev/null | awk '{print "compiler:", $6, $7, $8, $5, "bytes"}'
[ -x "$ck" ] || { echo "no runnable compiler: the build did not produce one"; exit 2; }

# A directory that is NOT a checkout, which is how the harness runs the checker.
d=$(mktemp -d /tmp/libfallback.XXXXXX)
printf 'import Prelude\n\ndef main : Nat := Nat.add 20 22\n' > "$d/input.wiz"
echo "--- running in $d with no -I root"
( cd "$d" && "$1/$ck" check --plain input.wiz 2>&1 | head -6 | cut -c1-150 )
echo "--- the lines above must NOT contain 'cannot find module Prelude'"
