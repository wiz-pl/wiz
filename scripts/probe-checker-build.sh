#!/usr/bin/env bash
# Just the checker build, with every line. The earlier probe piped it through `tail -6`,
# which cut the actual error off and left only "1 failed".
set -uo pipefail
cd "$1" || exit 2
./.lake/build/bin/grail build selfhost-checker > .scratch/checker-build.log 2>&1
echo "rc=$?"
grep -aE 'error|failed' .scratch/checker-build.log | head -20 | cut -c1-170
