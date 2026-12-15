#!/bin/sh
# Build the playground's Wasm module: the self-hosted Wiz frontend (selfhost/*.wiz,
# which is Wiz source) plus the parser's tables (`selfhost/Tables.wiz`, checked in),
# compiled to C by `wiz` and then to WebAssembly by Emscripten. The page (web/playground.html) calls its exported
# `wiz_playground_eval : String → String`, so there is no server and no main loop.
#
# The engine is the module graph `web/Playground.wiz` (`import selfhost.Modules`,
# `import selfhost.Tables`, the exports), built with `wiz build … -I .` like
# `selfhost/Main.wiz` — there is no concatenated `playground.wiz` any more. The module
# sources the run-time loader reads are written into Emscripten's MEMFS at instantiation
# (`--embed-file`): the whole `lib/` tree at `/lib`, the derived frontend closure
# (`wiz --selfhost-paths frontend`) at its own paths, and the two selfhost sources the
# closure excludes by design (`Tables` is added separately, `BuildInfo` is build-injected)
# so `import selfhost.X` resolves too. The loader is unchanged: `IO.readFile` serves them.
#
#   usage: web/build-playground.sh [OUT] [--gmp-src GMP.tar.xz] [--from DIR] [--opt LEVEL]
#   (OUT default web/out; needs .lake/build/bin/wiz, i.e. `lake build wiz` first.
#   --from DIR, or WIZ_PLAYGROUND_FROM=DIR: copy the engine a Nix build made instead
#   (`nix build .#wiz-playground`); local use is unchanged. --opt LEVEL: the C
#   optimisation level (1, 2, 3); the default is the compiler's -O2. emcc runs
#   binaryen's `wasm-opt` at -O2 and up, which needs ~17 GiB on this module; -O1 skips
#   it (2.3 GiB) for a module ~47 % larger. packages.wiz-playground builds at -O1 because
#   a 16 GB CI runner cannot hold the -O2 peak.)
#
# This is web/build.sh's pipeline with a different source and export; the infoview's
# module (wiz-infoview.mjs) is unchanged and can live in the same OUT directory.
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
GMPSRC=
FROM=${WIZ_PLAYGROUND_FROM:-}
OPT=
OUT_DIR=
while [ $# -gt 0 ]; do
  case "$1" in
    --gmp-src) GMPSRC=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); shift 2 ;;
    --from) FROM=$2; shift 2 ;;
    --opt) OPT=$2; shift 2 ;;
    *) OUT_DIR=$1; shift ;;
  esac
done
OUT=$(mkdir -p "${OUT_DIR:-$ROOT/web/out}" && cd "${OUT_DIR:-$ROOT/web/out}" && pwd)
# An engine built elsewhere (packages.wiz-playground): same files, no Emscripten, no nix.
if [ -n "$FROM" ]; then
  [ -f "$FROM/wiz-playground.mjs" ] || {
    echo "build-playground: $FROM/wiz-playground.mjs is missing (--from $FROM)" >&2; exit 1; }
  # the store's files are read-only and its `gmp/` is a 0555 directory: `--no-preserve=mode`
  # (GNU cp) copies them writable, so this OUT can be built into later
  cp -R --no-preserve=mode "$FROM"/. "$OUT"/
  echo "copied $OUT/wiz-playground.mjs from $FROM"
  exit 0
fi
# without emcc on the PATH, run again with Emscripten from nixpkgs
if ! command -v emcc >/dev/null; then
  set --; [ -z "$OUT_DIR" ] || set -- "$OUT_DIR"
  [ -z "$GMPSRC" ] || set -- "$@" --gmp-src "$GMPSRC"
  [ -z "$OPT" ] || set -- "$@" --opt "$OPT"
  exec nix shell nixpkgs#emscripten -c "$0" "$@"
fi
WIZ=${WIZ:-$ROOT/.lake/build/bin/wiz}

# Derive the emcc export list from the Wiz `export` declarations: they are the
# runtime entry points the host calls, and a hand copy drifts (the playground UI
# once dropped the 14 `wiz_loom_lsp_*` exports). The runtime/ownership helpers
# are not Wiz exports, so list them separately.
EXPORTS=$(
  sed -n 's/^export "\([^"]*\)".*/_\1/p' "$ROOT/web/Playground.wiz" |
    tr '\n' ','
)
EXPORTS="${EXPORTS%,}"
RUNTIME_EXPORTS="_free"
# (after the compiler's own -O2, so emcc's last -O wins)
# `-sMEMORY64` is a code-generation flag: emcc must see it when it compiles
# each unit (the module build makes one object per module), not only at the link.
CFLAGS="-sMEMORY64=1 -I$OUT/gmp -DWIZ_NO_THREADS -ffile-prefix-map=$ROOT=. -ffile-prefix-map=$OUT=."
[ -z "$OPT" ] || CFLAGS="$CFLAGS -O$OPT"

# 1. mini-gmp, as web/build.sh does (share web/out when both are built)
if [ ! -f "$OUT/gmp/mini-gmp.c" ]; then
  mkdir -p "$OUT/gmp"
  SRC=${GMPSRC:-$(nix build --inputs-from "$ROOT" --no-link --print-out-paths nixpkgs#gmp.src)}
  tar -C "$OUT/gmp" --strip-components=2 -xf "$SRC" --wildcards '*/mini-gmp/mini-gmp.[ch]'
  printf '#include "mini-gmp.h"\n' > "$OUT/gmp/gmp.h"
fi

# 2. The engine: `web/Playground.wiz` is the root of a real module graph. The derived
# frontend closure (`Wiz.Selfhost.frontendModules`, from the Lean helper) is used twice:
# once by `wiz build` (through `import selfhost.Modules`), and once below to know which
# sources to mount in the run-time filesystem — never as a hand list.
FILES=$("$WIZ" --selfhost-paths frontend)
[ -n "$FILES" ] || { echo "build-playground: the frontend closure is empty" >&2; exit 1; }

# 2b. The run-time filesystem: `--embed-file SRC@DEST` writes SRC into MEMFS at DEST
# (Emscripten's preload; it runs before any export call, so the synchronous loader never
# sees an empty FS). `lib/` is the whole library, as the install of the native
# self-hosted program ships it: the loader seeds Prelude/IO/Text/Std/Sys from it and a
# snippet may `import` any other module. `selfhost/Tables.wiz` is not in the frontend
# closure (the playground adds it as a module) and `selfhost/BuildInfo.wiz` is filtered
# out of the closure because a build overwrites it — both are mounted by name.
#
# The paths are absolute and contain no spaces (the repo path and Nix's /build/...);
# `wiz --ldflags` splits on spaces, so a spaced checkout would need a different shape.
EMBED="--embed-file $ROOT/lib@/lib"
for f in $FILES; do
  EMBED="$EMBED --embed-file $ROOT/$f@/$f"
done
EMBED="$EMBED --embed-file $ROOT/selfhost/Tables.wiz@/selfhost/Tables.wiz"
EMBED="$EMBED --embed-file $ROOT/selfhost/BuildInfo.wiz@/selfhost/BuildInfo.wiz"
# The playground's default environment (`web/PlaygroundDefaults.wiz`, the `Repr`
# instances the page's examples' `#eval` needs) is a normal module of the same FS.
EMBED="$EMBED --embed-file $ROOT/web/PlaygroundDefaults.wiz@/web/PlaygroundDefaults.wiz"

# 3. Wiz → C → wasm. wasm64 as in web/build.sh; the export is called from
# web/playground.js, and returns a malloc'ed UTF-8 string the page frees.
#
# The runtime's clean stops use setjmp/longjmp (runtime/rt_core.inc, runtime/rt_con.inc:
# `wiz_stop_run`), so a program that ends on purpose leaves the module alive.
# Emscripten's default SUPPORT_LONGJMP=emscripten implements that in wasm64; it needs no
# flag (and SUPPORT_LONGJMP=wasm works too, but is not required). The module exports
# `wiz_playground_exit` beside the two calls: the code of the last clean stop, read by
# web/playground-engine.js after each call.
(cd "$ROOT" && "$WIZ" --cc emcc --cflags "$CFLAGS" --gmp "$OUT/gmp/mini-gmp.c" \
  --ldflags "-sMEMORY64=1 -sSTACK_SIZE=67108864 --no-entry \
-sALLOW_MEMORY_GROWTH -sMODULARIZE -sEXPORT_ES6 -sENVIRONMENT=web,node \
-sEXPORTED_FUNCTIONS=$EXPORTS,$RUNTIME_EXPORTS \
-sEXPORTED_RUNTIME_METHODS=stringToNewUTF8,UTF8ToString \
-sDEFAULT_LIBRARY_FUNCS_TO_INCLUDE=\$stringToNewUTF8,\$UTF8ToString $EMBED" \
  build web/Playground.wiz -I "$ROOT" -o "$OUT/wiz-playground.mjs" --no-main)
# The static-complete page. The generator is the same Loom renderer as the runtime, so
# the tree and its hash cannot drift: `Page.initial`'s first paint, and
# `Loom.LiveApp.ssrHash` as `data-wiz-ssr`. With JavaScript off this is the page; with
# it on, `mount` adopts it (hash match) instead of replacing it.
set -- run -I "$ROOT/lib" "$ROOT/web/playground_static_gen.wiz"
[ -z "${WIZ_CFLAGS:-}" ] || set -- "$@" --cflags "$WIZ_CFLAGS"
[ -z "${WIZ_LDFLAGS:-}" ] || set -- "$@" --ldflags "$WIZ_LDFLAGS"
"$WIZ" "$@" > "$OUT/playground-static.json"
node "$ROOT/web/playground_static.mjs" "$ROOT/web/playground.html" \
  "$OUT/playground-static.json" "$OUT/playground.html"
cp "$ROOT/web/playground.js" \
  "$ROOT/web/playground.css" "$ROOT/web/overlays.css" "$ROOT/web/widgets.css" \
  "$ROOT/web/lsp-client.js" "$ROOT/web/widgets.js" \
  "$ROOT/web/playground-lsp.js" "$ROOT/web/selfhost-lsp-shim.js" \
  "$ROOT/web/playground-engine.js" \
  "$ROOT/web/squiggles.js" "$ROOT/web/completions.js" "$ROOT/web/hover.js" "$OUT/"
# The entry point imports the mount contract statically (web/framework/mount.js), which
# imports the driver, its patch applier and the adopt verifier.
mkdir -p "$OUT/framework"
cp "$ROOT"/web/framework/*.js "$OUT/framework/"
echo "built $OUT/wiz-playground.mjs"
