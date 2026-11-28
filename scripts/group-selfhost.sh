set -u
# Run from the worktree root (heavy --sshfs may copy via git; this file is committed).
mkdir -p .scratch
chmod +x .lake/build/bin/tests 2>/dev/null || true
# The case list comes from the *binary*, not from `Tests/`: a stale binary runs the old
# cases (this is how one gate measured an A23 case that had already been split in two).
if [ -n "$(find Tests -name '*.lean' -newer .lake/build/bin/tests -print -quit 2>/dev/null)" ]; then
  echo "warning: .lake/build/bin/tests is older than Tests/: run 'lake build tests' first (a stale binary runs the old case list)"
fi
# (`genSelfhostTables` is its own target, not built by `lake build tests`: a stale binary
# regenerates *old* tables from the current `Wiz/Parser/Builtin.lean`, silently dropping new
# parser rules — that is how the `#term` case failed in one gate. Build it first; incremental.)
lake build genSelfhostTables > .scratch/gen-build.log 2>&1 || echo "warning: building genSelfhostTables failed (see .scratch/gen-build.log)"
./.lake/build/bin/genSelfhostTables > .scratch/gen.log 2>&1
echo "gen rc=$?"
git status --porcelain -- selfhost/Tables.wiz selfhost/Protected.wiz selfhost/Runtime.wiz selfhost/Natives.wiz | head -6
./.lake/build/bin/tests "=selfhost" > .scratch/group-selfhost.log 2>&1
echo "selfhost rc=$? pass=$(grep -ac '✓' .scratch/group-selfhost.log) fail=$(grep -ac '✗' .scratch/group-selfhost.log)"
grep -a -m1 -A14 '✗' .scratch/group-selfhost.log | cut -c1-160
