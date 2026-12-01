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

# The concatenation only covers `compilerFiles`. A `selfhost/*.wiz` that is *not* in that
# list and is a module (`import ...` on its first line, e.g. the cubical solver `Cof.wiz`)
# would otherwise never be checked by anything: derive them from the files, not from a
# hand list. (`BackendJs.wiz` also starts with `import` but is a fragment *inside*
# `compilerFiles`, so membership is what decides, not the first line alone.)
python3 - "$root" > "$tmp/listed.txt" <<'PY'
import sys
sys.path.insert(0, sys.argv[1] + "/scripts")
import selfhost_files as sf
print("\n".join(sf.files("compilerFiles")))
PY
for f in "$root"/selfhost/*.wiz; do
  rel=$(printf "%s" "$f" | sed "s|^$root/||")
  grep -qx "$rel" "$tmp/listed.txt" && continue
  case "$(head -1 "$f")" in
    import\ *) "$root/.lake/build/bin/wiz" check "$f" -I "$root/lib" ;;
  esac
done
