#!/bin/sh
# Make a host cache directory reachable and writable by the Nix build user.
#
# CI restores caches as the runner; the derivation builds run as a `nixbld` user that
# cannot traverse the runner's home and does not own the restored files. The caches are
# the PR's own and the runner is ephemeral, so every prefix of the cache is made
# traversable and the cache itself writable. Used by `cache-build.sh` (the Lean `.lake`)
# and by ci.yml's `wiz` job (the Wiz elaboration cache).
set -eu
cache=$1
[ -d "$cache" ] || exit 0
p=$cache
while [ "$p" != "/" ]; do chmod o+x "$p" 2>/dev/null || true; p=$(dirname "$p"); done
chmod -R a+rwX "$cache" 2>/dev/null || true
