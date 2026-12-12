#!/usr/bin/env bash
# Build the checker from the CURRENT sources, and refuse to test a stale binary.
#
# `grail` itself generates `.grail/gen/checker.wiz` from `Wiz/Selfhost.lean`, so `grail`
# must be rebuilt BEFORE it is asked to build the checker — otherwise the generated program
# comes from the previous `grail`. That is what left `defaultLibRoot` undefined once.
set -uo pipefail
cd "$1" || exit 2

out=$(lake build wiz grail genSelfhostTables 2>&1)
lake_rc=$?
printf '%s\n' "$out" | tail -20
echo "lake rc=$lake_rc"
[ "$lake_rc" -ne 0 ] && exit 1

./.lake/build/bin/genSelfhostTables >/dev/null 2>&1
echo "gen rc=$?"

./.lake/build/bin/grail build selfhost-compiler > .scratch/checker-build.log 2>&1
rc=$?
echo "grail rc=$rc"
grep -aE 'error' .scratch/checker-build.log | head -8 | cut -c1-170

ck=.grail/bin/selfhost-compiler
if [ "$rc" -ne 0 ]; then
  echo "REFUSING to test: the build failed"
  exit 1
fi
if ! grep -q 'def defaultLibRoot' .grail/gen/compiler.wiz; then
  echo "REFUSING: the generated program has no defaultLibRoot (stale grail?)"
  exit 1
fi

d=$(mktemp -d /tmp/libfb.XXXXXX)
printf 'import Prelude\n\ndef main : Nat := Nat.add 20 22\n' > "$d/input.wiz"
echo "--- running in $d with no -I root"
( cd "$d" && "$1/$ck" check --plain 2>&1 | head -6 | cut -c1-140 )
