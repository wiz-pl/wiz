set -u
# Run from the worktree root (heavy --sshfs may copy via git; this file is committed).
mkdir -p .scratch
chmod +x .lake/build/bin/tests 2>/dev/null || true
./.lake/build/bin/genSelfhostTables > .scratch/gen.log 2>&1
echo "gen rc=$?"
git status --porcelain -- selfhost/Tables.wiz selfhost/Protected.wiz selfhost/Runtime.wiz selfhost/Natives.wiz | head -6
./.lake/build/bin/tests "=selfhost" > .scratch/group-selfhost.log 2>&1
echo "selfhost rc=$? pass=$(grep -ac '✓' .scratch/group-selfhost.log) fail=$(grep -ac '✗' .scratch/group-selfhost.log)"
grep -a -m1 -A14 '✗' .scratch/group-selfhost.log | cut -c1-160
