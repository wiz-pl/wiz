#!/usr/bin/env bash
# Just the checker build, with every line, and a REFUSAL to test a stale binary.
#
# Three times tonight a "result" came from a checker built before the change: `grail build`
# fails, the old `.grail/bin/selfhost-checker` is still there, and the test runs it. So this
# compares the binary's mtime with the newest source file it is built from and refuses.
set -uo pipefail
cd "$1" || exit 2

./.lake/build/bin/grail build selfhost-checker > .scratch/checker-build.log 2>&1
rc=$?
echo "grail rc=$rc"
grep -aE 'error' .scratch/checker-build.log | head -10 | cut -c1-170

ck=.grail/bin/selfhost-checker
newest=$(ls -t selfhost/*.wiz Wiz/Selfhost.lean 2>/dev/null | head -1)
echo "checker: $(stat -c '%y %s' "$ck" 2>/dev/null)"
echo "newest source: $(stat -c '%y' "$newest" 2>/dev/null) ($newest)"
if [ "$rc" -ne 0 ]; then
  echo "REFUSING to test: the build failed, so $ck is stale"
  exit 1
fi
if [ "$ck" -ot "$newest" ]; then
  echo "REFUSING to test: $ck is older than $newest"
  exit 1
fi

d=$(mktemp -d /tmp/libfb.XXXXXX)
printf 'import Prelude\n\ndef main : Nat := Nat.add 20 22\n' > "$d/input.wiz"
echo "--- running in $d with no -I root"
( cd "$d" && "$1/$ck" 2>&1 | head -8 | cut -c1-150 )
echo "--- must NOT contain 'cannot find module Prelude'"
