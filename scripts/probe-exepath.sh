#!/usr/bin/env bash
# Does `IO.exePath` give the path I assume? Print it and the candidates already resolved.
set -uo pipefail
cd "$1" || exit 2
d=$(mktemp -d /tmp/exepath.XXXXXX)
printf 'def t : Nat := 1\n' > "$d/input.wiz"
echo "--- checker invoked as an absolute path from $d"
( cd "$d" && "$1/.grail/bin/selfhost-compiler" check --plain input.wiz 2>&1 | head -4 | cut -c1-150 )
echo "--- and via a relative path"
( cd "$1" && .grail/bin/selfhost-compiler check --plain input.wiz 2>&1 | head -4 | cut -c1-150 )
