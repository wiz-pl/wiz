#!/usr/bin/env bash
# cs-perf: ONE heavy job that measures `scry cs` on generated C# corpora and then
# attributes the largest run to its phases.
#
#   cs-perf-run2.sh SIZES [--label NAME] [--big] [--phases]
#
# Run it through heavy:  heavy --sshfs --timeout 5400 -- bash cs-perf-run2.sh 1,2,4,8,16
#
# It builds `scry` twice from THIS tree: the plain binary (for the table) and, with
# `--phases`, a scratch copy of `scry/` whose `Scry.Cs` prints `PHASE <name> <ms>` to
# stderr at each cost centre (the scratch copy lives under $TMPDIR, so the worktree stays
# clean and the patch is visible in a script, not hidden in the tree).
#
# The toolchain is the tree's own (`nix build .#wiz`), as `.github/workflows/scry.yml`
# does; a fresh worktree has no `.lake`, and grail needs `--std <tree>/lib`.
# `HEAVY_NO_BUILD=1` reuses `scry/build/scry` and skips the phase build.
set -u
repo=$(cd "$(dirname "$0")/../.." && pwd)
sizes=${1:?usage: cs-perf-run2.sh SIZES [--label NAME] [--big] [--phases]}
shift
label=run; phases=0; big=""
for a in "$@"; do
  case "$a" in
    --phases) phases=1;;
    --phases2) phases=2;;
    --big) big=--big;;
    --label=*) label=${a#--label=};;
  esac
done
cd "$repo" || exit 2
echo "== job $(date -Is) commit $(git -C "$repo" rev-parse --short HEAD) worktree $repo"
out=${TMPDIR:-/tmp}/csperf
mkdir -p "$out"

# --- toolchain, grammar, binary ---------------------------------------------------------
if [ "${HEAVY_NO_BUILD:-0}" = 1 ]; then
  bin="$repo/scry/build/scry"
  [ -x "$bin" ] || bin="$repo/scry/.grail/bin/scry"
  grail=""
else
  nix build "$repo#wiz" --no-link --print-out-paths -L > "$out/build-wiz.log" 2>&1
  st=$?
  echo "nix build #wiz exit $st"
  [ $st -eq 0 ] || { tail -20 "$out/build-wiz.log"; exit $st; }
  wizout=$(tail -1 "$out/build-wiz.log")
  echo "wiz=$wizout"
  grail="$wizout/bin/grail"
  "$grail" --version
  # `src/Scry/NativeLink.wiz` reads `../../native/tree-sitter-c-sharp/src/parser.c`; the
  # out-link is gitignored, and an sshfs job does not follow a controller-side symlink
  # into the store, so materialise it as a directory on the node.
  gram=scry/native/tree-sitter-c-sharp
  if [ ! -e "$gram/src/parser.c" ]; then
    store=${CS_PERF_GRAMMAR:-/nix/store/0csld3xb0j474a1cwfzh6z6b40zssi30-tree-sitter-c-sharp-0.23.5}
    if [ -e "$store/src/parser.c" ]; then
      rm -f "$gram" 2>/dev/null || { echo "cannot replace $gram"; exit 3; }
      mkdir -p "$gram"
      cp -a "$store"/. "$gram"/ && echo "grammar: copied $store"
    else
      echo "grammar: neither $gram nor $store is readable"; exit 3
    fi
  fi
  mkdir -p "$repo/.lake/build/bin"
  [ -e "$repo/.lake/build/bin/grail" ] || ln -s "$grail" "$repo/.lake/build/bin/grail"
  echo "grail build scry (tree=$repo/scry)..."
  ( cd "$repo/scry" && "$grail" --std "$repo/lib" build scry ) > "$out/build-scry.log" 2>&1
  st=$?
  echo "grail build scry exit $st"
  [ $st -eq 0 ] || { tail -40 "$out/build-scry.log"; exit $st; }
  bin="$repo/scry/build/scry"
  [ -x "$bin" ] || bin="$repo/scry/.grail/bin/scry"
fi
[ -x "$bin" ] || { echo "no binary at $bin"; exit 2; }
echo "bin=$bin"

script_dir="$repo/scry/scripts"
python3 "$script_dir/cs-perf-bench.py" --bin "$bin" --sizes "$sizes" --label "$label" \
  --timeout "${CS_PERF_TIMEOUT:-600}" $big
st=$?
echo "bench exit $st"

# --- the phase build --------------------------------------------------------------------
if [ "$phases" != 0 ] && [ -n "$grail" ]; then
  # `--phases` = phase 1 only (the phases `Scry.Cs` sees); `--phases2` = phase 1 then the
  # per-step attribution inside the merged pass (`cs-perf2-phase2.py`).
  scratch="$out/phase-tree"
  rm -rf "$scratch"; mkdir -p "$scratch"
  cp -a "$repo/scry" "$scratch/scry"
  rm -rf "$scratch/scry/build" "$scratch/scry/.grail"
  python3 "$script_dir/cs-perf-phase-patch.py" "$scratch/scry/src" || exit 4
  if [ "$phases" = 2 ]; then
    python3 "$script_dir/cs-perf2-phase2.py" "$scratch/scry/src" || exit 4
  fi
  mkdir -p "$scratch/.lake/build/bin"
  ln -sf "$grail" "$scratch/.lake/build/bin/grail"
  echo "== phase build $(date -Is)"
  ( cd "$scratch/scry" && "$grail" --std "$repo/lib" build scry ) > "$out/build-phase.log" 2>&1
  ps=$?
  echo "phase build exit $ps"
  if [ $ps -ne 0 ]; then tail -40 "$out/build-phase.log"; else
    pbin="$scratch/scry/build/scry"
    last=$(echo "$sizes" | awk -F, '{print $NF}')
    log="$out/phase-$last.log"
    echo "== phase run size $last $(date -Is)"
    timeout "${CS_PERF_TIMEOUT:-900}" "$pbin" cs --bundle "$out/phase-$last.bundle" \
      "$out/corpus/$last" > "$log" 2>&1
    echo "phase run exit $?"
    echo "-- phase summary (size $last):"
    grep '^PHASE' "$log" | grep -v '^PHASE2' | python3 "$script_dir/cs-perf-phase-summary.py"
    if [ "$phases" = 2 ]; then
      echo "-- phase2 summary (size $last):"
      python3 "$script_dir/cs-perf-phase-merge.py" < "$log"
    fi
  fi
fi
echo "== done $(date -Is)"
