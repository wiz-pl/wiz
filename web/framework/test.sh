#!/bin/sh
# Test the browser half of lib/Web/Loom.wiz: render a component tree and its patches
# with the Wiz compiler, then apply the patches to the SSR HTML in a Node test double
# of the DOM (web/framework/minidom.mjs) and compare with the SSR of the next state.
# No browser and no Emscripten are needed (unlike web/test.sh).
#
#   usage: web/framework/test.sh
#          WIZ=/path/to/wiz web/framework/test.sh
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
WIZ=${WIZ:-$ROOT/.lake/build/bin/wiz}
[ -x "$WIZ" ] || { echo "no wiz binary at $WIZ (build it, or set WIZ=)" >&2; exit 1; }
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT

# The compiler flags (GMP's include and library) come from /workspace/wiz-env.sh in the
# dev shell; without them a plain `wiz run` still works where GMP is in the default path.
# `-I lib`: the framework's own modules (lib/Web/Loom.wiz) are in the checkout's library,
# which a toolchain built before the rename or from another commit does not have.
set -- run -I "$ROOT/lib" "$ROOT/web/framework/gen.wiz"
if [ -n "${WIZ_CFLAGS:-}" ]; then set -- "$@" --cflags "$WIZ_CFLAGS"; fi
if [ -n "${WIZ_LDFLAGS:-}" ]; then set -- "$@" --ldflags "$WIZ_LDFLAGS"; fi
"$WIZ" "$@" > "$OUT/fixture.json"
node "$ROOT/web/framework/test.mjs" "$OUT/fixture.json"
# The normalised SSR tree hash (`Loom.ssrHash`): the Wiz fixture, then the rules the
# adopt decision relies on (attribute order/white space equal, a real change/key differs,
# a witness collision replaces).
set -- run -I "$ROOT/lib" "$ROOT/web/framework/hash_gen.wiz"
if [ -n "${WIZ_CFLAGS:-}" ]; then set -- "$@" --cflags "$WIZ_CFLAGS"; fi
if [ -n "${WIZ_LDFLAGS:-}" ]; then set -- "$@" --ldflags "$WIZ_LDFLAGS"; fi
"$WIZ" "$@" > "$OUT/hash.json"
node "$ROOT/web/framework/hash_test.mjs" "$OUT/hash.json"
# The morph fallback (focus/selection/value preservation, keyed moves): Node only.
node "$ROOT/web/framework/morph_test.mjs"
# The applier's contract: one table, both paths giving one serialised DOM, and a batch
# that cannot be applied in full discarded rather than half applied. Node only.
node "$ROOT/web/framework/applier_test.mjs"
# The patch-op contract across the boundary: every Loom.Patch op is a host PATCH_OPS
# entry, read from lib/Web/Loom.wiz. Node only.
node "$ROOT/web/framework/patch_ops_test.mjs"
# The driver's ABI (event strings, payloads, onStep, js_patch): Node only, no wiz.
node "$ROOT/web/framework/driver_test.mjs"
# The i32 word entry (`wiz-web/1`, web/step.c): a runtime built from step_gen.wiz
# exports the i64 step and links the shim, and its C half calls both.
set -- run -I "$ROOT/lib" "$ROOT/web/framework/step_gen.wiz"
if [ -n "${WIZ_CFLAGS:-}" ]; then set -- "$@" --cflags "$WIZ_CFLAGS"; fi
if [ -n "${WIZ_LDFLAGS:-}" ]; then set -- "$@" --ldflags "$WIZ_LDFLAGS"; fi
"$WIZ" "$@" > "$OUT/step.txt"
grep -qF 'step: all checks passed' "$OUT/step.txt" && echo "ok (step words)" || {
  echo "FAIL (step words)"; cat "$OUT/step.txt"; exit 1; }
# The mount contract (one export; element, module, events, host capabilities): Node only.
node "$ROOT/web/framework/mount_test.mjs"
# The wire envelope/monitor and the adopt/replace contract: Node only.
node "$ROOT/web/framework/wire_test.mjs"
# The typed style/class encoder/validator (row 11): Node only.
node "$ROOT/web/framework/style_test.mjs"
# The page is the mount contract (no ABI calls of its own): source-level, Node only.
node "$ROOT/web/playground_entry_test.mjs"
# A runtime that cannot start is a text reason, not a second UI: Node only.
node "$ROOT/web/playground_start_test.mjs"
# The editor overlays over the Loom page's child-index patch paths: Node only.
node "$ROOT/web/loom_overlay_test.mjs"
