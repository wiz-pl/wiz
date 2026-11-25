#!/usr/bin/env bash
# cs-perf2: one heavy job that builds `scry` from this tree and measures `scry cs` on
# generated C# corpora, with the phase attribution (and optionally the per-step one).
#
#   cs-perf2-run.sh SIZES [--label NAME] [--big] [--phases] [--phases2] [--no-build]
#
# Run it through heavy:  heavy --sshfs --timeout 5400 -- bash scry/scripts/cs-perf2-run.sh 1,2,4,8,16
#
# The toolchain is built **once** (`nix build .#wiz`) and shares the `$TMPDIR` scratch tree
# with the phase builds; the plain binary is `scry/build/scry`, and every phase build is
# a copy of `scry/` with a patch applied (`cs-perf-phase-patch.py`,
# `cs-perf2-phase2.py`) kept outside the worktree, so HEAD stays clean and the patches are
# readable scripts rather than hidden edits.
#
# `--no-build` reuses the binary the same job (or an earlier one) left in
# `$TMPDIR/csperf/scry/build/scry`.
set -u
repo=$(cd "$(dirname "$0")/../.." && pwd)
sizes=${1:?usage: cs-perf2-run.sh SIZES [--label NAME] [--big] [--phases] [--phases2] [--no-build]}
shift
label=run; phases=0; big=""; nobuild=0
for a in "$@"; do
  case "$a" in
    --phases) phases=1;;
    --phases2) phases=2;;
    --big) big=--big;;
    --no-build) nobuild=1;;
    --label=*) label=${a#--label=};;
  esac
done
cd "$repo" || exit 2
out=${TMPDIR:-/tmp}/csperf
mkdir -p "$out"
echo "== job $(date -Is) commit $(git -C "$repo" rev-parse --short HEAD) worktree $repo"
git -C "$repo" status --porcelain | head -5

build_scratch() { # <name> <src-dir-to-copy-from> <patch-script>...
  local name=$1 from=$2; shift 2
  local d="$out/$name"
  rm -rf "$d"; mkdir -p "$d"
  cp -a "$from/scry" "$d/scry"
  rm -rf "$d/scry/build" "$d/scry/.grail"
  for p in "$@"; do
    python3 "$p" "$d/scry/src" || return 4
  done
  mkdir -p "$d/.lake/build/bin"
  ln -sf "$grail" "$d/.lake/build/bin/grail"
  ( cd "$d/scry" && "$grail" --std "$repo/lib" build scry ) > "$out/build-$name.log" 2>&1
  local st=$?
  echo "build $name exit $st"
  [ $st -eq 0 ] || { tail -40 "$out/build-$name.log"; return $st; }
  return 0
}

grail=${GRAIL:-}
if [ "$nobuild" = 1 ]; then
  bin="$out/scry/build/scry"
  [ -x "$bin" ] || { echo "--no-build but no $bin"; exit 2; }
else
  nix build "$repo#wiz" --no-link --print-out-paths -L > "$out/build-wiz.log" 2>&1
  st=$?
  echo "nix build #wiz exit $st"
  [ $st -eq 0 ] || { tail -30 "$out/build-wiz.log"; exit $st; }
  wizout=$(tail -1 "$out/build-wiz.log")
  grail="$wizout/bin/grail"
  echo "wiz=$wizout"
  "$grail" --version
  # `src/Scry/NativeLink.wiz` reads the grammar's `src/parser.c` from
  # `scry/native/tree-sitter-c-sharp` (a `nix build` out-link locally). Over sshfs the
  # out-link is not followed, so materialise it as a directory on the controller-visible
  # tree (the same `$TMPDIR` copy the job sees).
  gram="$out/grammar"
  if [ ! -e "$gram/src/parser.c" ]; then
    store=${CS_PERF_GRAMMAR:-/nix/store/0csld3xb0j474a1cwfzh6z6b40zssi30-tree-sitter-c-sharp-0.23.5}
    if [ -e "$store/src/parser.c" ]; then
      mkdir -p "$gram"; cp -a "$store"/. "$gram"/
      echo "grammar: copied $store"
    elif [ -e "$repo/scry/native/tree-sitter-c-sharp/src/parser.c" ]; then
      cp -a "$repo/scry/native/tree-sitter-c-sharp" "$gram"
      echo "grammar: copied the tree's directory"
    else
      echo "grammar: not found"; exit 3
    fi
    rm -f "$repo/scry/native/tree-sitter-c-sharp"
    ln -s "$gram" "$repo/scry/native/tree-sitter-c-sharp"
  fi
  mkdir -p "$repo/.lake/build/bin"
  [ -e "$repo/.lake/build/bin/grail" ] || ln -s "$grail" "$repo/.lake/build/bin/grail"
  echo "grail build scry (tree=$repo/scry)..."
  ( cd "$repo/scry" && "$grail" --std "$repo/lib" build scry ) > "$out/build-scry.log" 2>&1
  st=$?
  echo "grail build scry exit $st"
  [ $st -eq 0 ] || { tail -40 "$out/build-scry.log"; exit $st; }
  mkdir -p "$out/scry"
  rm -rf "$out/scry"; cp -a "$repo/scry/build" "$out/scry/build"
  bin="$repo/scry/build/scry"
fi
echo "bin=$bin"

python3 "$repo/scry/scripts/cs-perf-bench.py" --bin "$bin" --sizes "$sizes" --label "$label" \
  --timeout "${CS_PERF_TIMEOUT:-600}" $big
echo "bench exit $?"

if [ "$phases" != 0 ]; then
  last=$(echo "$sizes" | awk -F, '{print $NF}')
  patches=("$repo/scry/scripts/cs-perf-phase-patch.py")
  [ "$phases" = 2 ] && patches+=("$repo/scry/scripts/cs-perf2-phase2.py")
  build_scratch phase "$repo" "${patches[@]}" || exit 4
  pbin="$out/phase/scry/build/scry"
  for n in $(echo "$sizes" | tr ',' ' '); do
    log="$out/phase-$n.log"
    echo "== phase run size $n $(date -Is)"
    timeout "${CS_PERF_TIMEOUT:-600}" "$pbin" cs --bundle "$out/phase-$n.bundle" "$out/corpus/$n" \
      > "$log" 2>&1
    echo "phase run $n exit $?"
    echo "-- phases (size $n):"
    python3 "$repo/scry/scripts/cs-perf-phase-merge.py" < "$log"
  done
  echo "phase last=$last"
fi
echo "== done $(date -Is)"
