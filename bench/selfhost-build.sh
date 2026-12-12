#!/usr/bin/env bash
# Build the two toolchains that bench/selfhost-bench.py compares: the Lean host
# (.lake/build/bin/wiz) and the self-hosted compiler with its driver and cache
# (bench/.build/selfhost, built from the checked-in module graph).
#
#   usage: bench/selfhost-build.sh [OUT]
#
# OUT is the scratch directory (default bench/.build).  Run it under heavy; the
# self-hosted compiler build is the expensive half:
#
#   heavy --mem 6G bench/selfhost-build.sh
#
# The C toolchain flags come from the environment (the dev shell sets WIZ_CFLAGS,
# WIZ_LDFLAGS, WIZ_GC_CFLAGS and WIZ_GC_LDFLAGS).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
OUT=${1:-$ROOT/bench/.build}
cd "$ROOT"

lake build wiz
mkdir -p "$OUT/toolchain"

# The program is the module graph, so build a copy of the sources under the root the
# module names are relative to (`import selfhost.Cli` is `selfhost/Cli.wiz`). The build
# identity keeps its development defaults: "" lets the driver find `lib/` in the
# checkout's ancestors from `bench/.build/`.
mkdir -p "$OUT/toolchain/selfhost"
cp selfhost/*.wiz "$OUT/toolchain/selfhost/"
./.lake/build/bin/wiz build "$OUT/toolchain/selfhost/Main.wiz" -I "$OUT/toolchain" -o "$OUT/selfhost" \
  --cflags "${WIZ_CFLAGS:-}" --ldflags "${WIZ_LDFLAGS:-}"

echo "built $ROOT/.lake/build/bin/wiz and $OUT/selfhost"
