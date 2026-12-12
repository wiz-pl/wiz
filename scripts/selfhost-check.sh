#!/usr/bin/env bash
# The self-hosted module graph through the *host* checker: a cc-free gate before a heavy
# selfhost build. It catches what the compiler build would (a duplicate `__root__` name,
# non-structural recursion, a construct the host refuses) in minutes, instead of after
# the C build:
#
#   scripts/selfhost-check.sh
#
# The root is the checked-in `selfhost/Main.wiz`; `selfhost.Cli` and the rest resolve
# under the package root (`-I "$root"`), and the library under `lib`.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
"$root/.lake/build/bin/wiz" check "$root/selfhost/Main.wiz" -I "$root" -I "$root/lib"

# A `selfhost/*.wiz` that the module graph does not reach and is a module (`import ...` on its
# first line, e.g. the cubical solver `Cof.wiz`) is checked on its own; membership is
# what decides, not the first line alone (`BackendJs.wiz` also starts with `import` but
# is in the list).
python3 - "$root" > "${TMPDIR:-/tmp}/wiz-selfhost-listed.txt" <<'PY'
import sys
sys.path.insert(0, sys.argv[1] + "/scripts")
import selfhost_files as sf
print("\n".join(sf.files("compilerFiles")))
PY
for f in "$root"/selfhost/*.wiz; do
  rel=$(printf "%s" "$f" | sed "s|^$root/||")
  grep -qx "$rel" "${TMPDIR:-/tmp}/wiz-selfhost-listed.txt" && continue
  case "$(head -1 "$f")" in
    import\ *) "$root/.lake/build/bin/wiz" check "$f" -I "$root" -I "$root/lib" ;;
  esac
done
