#!/bin/sh
# The Nix selfhost derivation builds the program from the checked-in module graph
# (`selfhost/Main.wiz` + its imports) and bakes its library root (`$out/lib`): the cases
# run it from their cache and temp directories, so "beside the executable" cannot find
# `Prelude.wiz`. The build identity is a module of its own (`selfhost/BuildInfo.wiz`),
# which the derivation overwrites with the release string, the source hash and that root.
# This probe checks the contract without a Nix build: `--selfhost-buildinfo compiler
# --lib-root` emits the module whose `defaultLibRoot` is exactly that path, and the path
# can hold the library the install phase copies there.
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
"$tests" --selfhost-buildinfo compiler --lib-root "$tmp/lib" > "$tmp/BuildInfo.wiz"
if ! grep -F "def defaultLibRoot : String := \"$tmp/lib\"" "$tmp/BuildInfo.wiz" >/dev/null; then
  echo "probe-selfhost-libroot: the generated BuildInfo does not bake '$tmp/lib'" >&2
  exit 1
fi
cp -R lib/. "$tmp/lib/"
"$tests" --selfhost-identity compiler > "$tmp/bin/compiler.selfhost-id"
n=$(grep -c 'def defaultLibRoot' "$tmp/BuildInfo.wiz")
if [ "$n" -ne 1 ]; then
  echo "probe-selfhost-libroot: $n defaultLibRoot definitions (want 1)" >&2
  exit 1
fi
echo "probe-selfhost-libroot: defaultLibRoot = $tmp/lib; $(find "$tmp/lib" -name '*.wiz' | wc -l) library modules installed"
