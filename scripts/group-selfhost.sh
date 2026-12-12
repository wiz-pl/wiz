set -u
# Run from the worktree root (heavy --sshfs may copy via git; this file is committed).
mkdir -p .scratch
# `--rsync` runs a clean checkout of the submitted sha, so there is no `.lake` to run: build
# the binaries here rather than trusting the caller to have built them. The build STREAMS to
# its log (a captured build log showed nothing for twenty minutes and looked hung).
lake build wiz tests genSelfhostTables > .scratch/build-selfhost.log 2>&1
brc=$?
echo "build rc=$brc (full log: .scratch/build-selfhost.log)"
[ "$brc" -ne 0 ] && { grep -n -A3 'error:' .scratch/build-selfhost.log | head -16 | cut -c1-160; exit 1; }
chmod +x .lake/build/bin/tests 2>/dev/null || true
# The case list comes from the *binary*, not from `Tests/`: a stale binary runs the old
# cases (this is how one gate measured an A23 case that had already been split in two).
if [ -n "$(find Tests -name '*.lean' -newer .lake/build/bin/tests -print -quit 2>/dev/null)" ]; then
  echo "warning: .lake/build/bin/tests is older than Tests/ (the build above should have refreshed it)"
fi
# `genSelfhostTables` is its own target (now built above): a stale binary regenerates *old*
# tables from the current `Wiz/Parser/Builtin.lean`, silently dropping new parser rules —
# that is how the `#term` case failed in one gate.uild.log)"
./.lake/build/bin/genSelfhostTables > .scratch/gen.log 2>&1
echo "gen rc=$?"
# `heavy --rsync` runs a detached checkout with no .git: the generated tables cannot be
# diffed against a commit there, so say so instead of printing git's fatal.
if git rev-parse --git-dir > /dev/null 2>&1; then
  git status --porcelain -- selfhost/Tables.wiz selfhost/Protected.wiz selfhost/Runtime.wiz selfhost/Natives.wiz | head -6
else
  echo "(detached checkout: generated tables not compared with a commit)"
fi
./.lake/build/bin/tests "=selfhost" > .scratch/group-selfhost.log 2>&1
rc=$?
echo "selfhost rc=$rc pass=$(grep -ac '✓' .scratch/group-selfhost.log) fail=$(grep -ac '✗' .scratch/group-selfhost.log)"
grep -a -m1 -A14 '✗' .scratch/group-selfhost.log | cut -c1-160
# (the ledger must not record a red or truncated group as clean; `grep` above exits 0
# when it *finds* a failure, which is the opposite of what the job status should say)
exit "$rc"
