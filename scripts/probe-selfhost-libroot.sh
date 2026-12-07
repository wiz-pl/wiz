#!/bin/sh
# The Nix selfhost derivation builds the program away from the checkout and bakes its
# library root (`$out/lib`): the cases run it from their cache and temp directories, so
# "beside the executable" cannot find `Prelude.wiz`. This probe checks the contract the
# derivation relies on, without a Nix build: `--selfhost-source compiler --lib-root`
# emits a source whose `defaultLibRoot` is exactly that path, and the path can hold the
# library the install phase copies there.
#
# Run after `lake build wiz tests` (or `make tests`).
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=${TMPDIR:-/tmp}/wiz-selfhost-libroot-probe
rm -rf "$tmp"
mkdir -p "$tmp/bin" "$tmp/lib"
cd "$root"
tests=.lake/build/bin/tests
[ -x "$tests" ] || { echo "probe-selfhost-libroot: no $tests: build tests first" >&2; exit 2; }
"$tests" --selfhost-source compiler --lib-root "$tmp/lib" > "$tmp/compiler.wiz"
if ! grep -F "def defaultLibRoot : String := \"$tmp/lib\"" "$tmp/compiler.wiz" >/dev/null; then
  echo "probe-selfhost-libroot: the emitted source does not bake '$tmp/lib'" >&2
  exit 1
fi
cp -R lib/. "$tmp/lib/"
"$tests" --selfhost-identity compiler > "$tmp/bin/compiler.selfhost-id"
n=$(grep -c 'def defaultLibRoot' "$tmp/compiler.wiz")
if [ "$n" -ne 1 ]; then
  echo "probe-selfhost-libroot: $n defaultLibRoot definitions (want 1)" >&2
  exit 1
fi
echo "probe-selfhost-libroot: defaultLibRoot = $tmp/lib; $(find "$tmp/lib" -name '*.wiz' | wc -l) library modules installed"
