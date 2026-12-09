#!/bin/sh
# Build the Lean host against the pull request's read-write `.lake` cache.
#
# The cache is a host directory, not a store path and not a tarball: the derivation
# (`flake.nix`'s `lib.withLakeDir`) symlinks its `.lake` at the directory and Lake
# reads and writes it in place. The build runs with the sandbox disabled because the
# directory is outside the store; only PR/local builds call this script (the release,
# merge-queue and master paths keep the pure, sandboxed `nix build .#wiz .#tests`).
#
# The toolchain stamp is not needed: the CI cache key names flake.lock and
# lean-toolchain, and a cache directory reused under another key is a cold build inside
# the same derivation. A failed build still leaves the modules it compiled in the
# directory; the caller saves them with `if: always()`.
#
#   scripts/cache-build.sh .cache/lean wiz tests
#       prints `wiz=<store path>` and `tests=<store path>`. The paths are this
#       derivation's (a PR's differ from the pure build's; the caller passes them on).
#
# Local builds do not need this script: `lake build wiz grail tests` writes the same
# `.lake` directory. The CI passes `.cache/lean` because the Actions cache entry owns
# that path.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)

usage() {
  sed -n '2,/^set -eu$/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'
}

system() {
  if [ -n "${NIX_SYSTEM:-}" ]; then
    printf '%s\n' "$NIX_SYSTEM"
  else
    nix eval --impure --raw --expr builtins.currentSystem
  fi
}

case ${1:-} in
  -h|--help)
    usage
    ;;
  *)
    # (the documented interface is `cache-build.sh CACHE ATTR...`; the earlier
    # parser also demanded a `build` keyword the header, ci.yml and docs never
    # pass -- CI 48419247635 printed the usage and exited 2 in the lean step)
    [ $# -ge 2 ] || { usage >&2; exit 2; }
    cache=$1
    shift
    mkdir -p "$cache"
    cache=$(cd "$cache" && pwd)
    # The derivation's build runs as the Nix build user and `mkdir -p`s the cache
    # path. The checkout lives under the runner's home, which that user cannot
    # traverse (CI 48421931286: `mkdir: cannot create directory '/home/runner'`), so
    # make every prefix traversable and the cache itself writable. The runner is
    # ephemeral; the directory is the PR's own cache.
    p=$cache
    while [ "$p" != "/" ]; do chmod o+x "$p" 2>/dev/null || true; p=$(dirname "$p"); done
    chmod -R a+rwX "$cache" 2>/dev/null || true
    sys=$(system)
    for attr in "$@"; do
      out=$(nix build -L --impure --no-link --print-out-paths --option sandbox false \
        --expr "
          let f = builtins.getFlake \"$root\";
          in (f.lib.\"$sys\".withLakeDir \"$cache\").$attr")
      printf '%s=%s\n' "$attr" "$out"
    done
    ;;
esac
