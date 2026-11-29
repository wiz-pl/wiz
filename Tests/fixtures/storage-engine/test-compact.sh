#!/bin/sh
# Check and run the slice-3 compaction/retention work (compiled: the file natives are
# `wiz run` code).
#   Tests/fixtures/storage-engine/test-compact.sh [PATH-TO-WIZ]
# The default binary is the worktree's own build (`.lake/build/bin/wiz`), so the runtime
# and lib/Sys.wiz used are the ones in this tree. If `cc` or GMP is not on the path, run
# this from the nix dev shell, or put the two flags in WIZ_RUN_FLAGS:
#   WIZ_RUN_FLAGS='--cflags "-I…/gmp/include" --ldflags "-L…/gmp/lib"' Tests/fixtures/storage-engine/test-compact.sh
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
wiz=${1:-${WIZ:-$root/.lake/build/bin/wiz}}
run_flags=${WIZ_RUN_FLAGS:-}
cd "$root"
"$wiz" check lib/Scry/QuireRegistry.wiz
"$wiz" check lib/Scry/QuireCompact.wiz
"$wiz" check Tests/fixtures/storage-engine/CompactPure.wiz
"$wiz" check lib/Scry/QuireMmap.wiz
# shellcheck disable=SC2086
"$wiz" run -I Tests/fixtures/storage-engine $run_flags Tests/fixtures/storage-engine/CompactTest.wiz
