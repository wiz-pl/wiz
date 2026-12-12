#!/usr/bin/env bash
# cs-perf2: measure `scry cs` on real C# trees, numbers only, one heavy job per pair.
#
#   cs-perf2-real.sh SRC_DIR... [--label NAME] [--sizes 1,2,4,8,16]
#
# Run it through heavy:  heavy --sshfs --timeout 5400 -- bash /workspace/wt/cs-perf2/scry/scripts/cs-perf2-real.sh /workspace/Nexus/src/Crux.Domain --label after --sizes 1,4,16
#
# The corpora here are prefixes of a real directory's `.cs` files, copied into `$TMPDIR` (so
# the tree is never written), sorted by name: the same shape as the lane's report. The
# numbers only leave the machine (rule 24: no private source, paths or names in the repo).
# `--patched` times the fix as well, from the same build; without it only the tree is timed.
set -u
repo=/workspace/wt/cs-perf2
label=run; sizes=1,4,16; patched=0; srcs=()
for a in "$@"; do
  case "$a" in
    --label=*) label=${a#--label=};;
    --sizes=*) sizes=${a#--sizes=};;
    --patched) patched=1;;
    *) srcs+=("$a");;
  esac
done
[ ${#srcs[@]} -ge 1 ] || { echo "usage: cs-perf2-real.sh SRC_DIR... [--label=NAME] [--sizes=1,4,16] [--patched]"; exit 2; }
echo "== job $(date -Is) commit $(git -C "$repo" rev-parse --short HEAD)"
nix build "$repo#wiz" --no-link --print-out-paths -L > /tmp/csperf-real-wiz.log 2>&1
st=$?
echo "nix build #wiz exit $st"
[ $st -eq 0 ] || { tail -20 /tmp/csperf-real-wiz.log; exit $st; }
grail=$(tail -1 /tmp/csperf-real-wiz.log)/bin/grail
"$grail" --version
mkdir -p "$repo/.lake/build/bin"
[ -e "$repo/.lake/build/bin/grail" ] || ln -s "$grail" "$repo/.lake/build/bin/grail"
gram="$repo/scry/native/tree-sitter-c-sharp"
if [ ! -e "$gram/src/parser.c" ]; then
  store=/nix/store/0csld3xb0j474a1cwfzh6z6b40zssi30-tree-sitter-c-sharp-0.23.5
  rm -f "$gram"; mkdir -p "$gram"; cp -a "$store"/. "$gram"/ && echo "grammar: copied"
fi
( cd "$repo/scry" && "$grail" --std "$repo/lib" build scry ) > /tmp/csperf-real-build.log 2>&1
st=$?
echo "grail build scry exit $st"
[ $st -eq 0 ] || { tail -30 /tmp/csperf-real-build.log; exit $st; }

out=/tmp/csperf-real
mkdir -p "$out"
for src in "${srcs[@]}"; do
  mapfile -t all < <(find "$src" -name '*.cs' | sort)
  echo "# $src: ${#all[@]} .cs file(s)"
  for n in $(echo "$sizes" | tr ',' ' '); do
    d="$out/$(basename "$src")-$n"
    rm -rf "$d"; mkdir -p "$d"
    i=0
    for f in "${all[@]}"; do
      [ "$i" -ge "$n" ] && break
      cp "$f" "$d/f$(printf '%05d' "$i").cs"; i=$((i+1))
    done
    sz=$(du -sk "$d" | awk '{print $1}')
    t0=$(date +%s%N)
    timeout 300 "$repo/scry/build/scry" cs "$d" > "$out/$label-$n.log" 2>&1
    st=$?
    t1=$(date +%s%N)
    ms=$(( (t1 - t0) / 1000000 ))
    echo "$label n=$n Kbytes=$sz status=$st ms=$ms $(head -c 120 "$out/$label-$n.log" | tr '\n' ' ')"
  done
done
echo "== done $(date -Is)"
