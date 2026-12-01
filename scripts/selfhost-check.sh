#!/usr/bin/env bash
# The concatenated self-hosted program through the *host* checker: a cc-free gate before
# a heavy selfhost build. It catches what a compiler build would (duplicate declarations
# across the one concatenated namespace, non-structural recursion, a construct the host
# refuses) in seconds, instead of after a ten-minute build:
#
#   scripts/selfhost-check.sh
#
# The source is `Selfhost.compilerSource`'s (`selfhost_files.source` derives the header from
# `Wiz/Selfhost.lean`; do not hand-copy `import IO/Std/Sys` + defaultLibRoot here — the
# header must be the one the real build uses).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/wiz-selfhost-check.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
python3 - "$root" "$tmp/compiler.wiz" <<'PY'
import sys
root = sys.argv[1]
sys.path.insert(0, root + "/scripts")
import selfhost_files as sf
open(sys.argv[2], "w").write(sf.source("compilerFiles", lib_root=root + "/lib"))
PY
"$root/.lake/build/bin/wiz" check "$tmp/compiler.wiz" -I "$root/lib"
