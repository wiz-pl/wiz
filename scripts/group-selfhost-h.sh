set -u
# Run from the worktree root (heavy --sshfs may copy via git; this file is committed).
mkdir -p .scratch
# tcparity: the compiler program now elaborates (0 errors). Regenerate the tables and run
# the whole `=selfhost` group on the committed sources; the backend cases are the point.
chmod +x .lake/build/bin/tests 2>/dev/null || true
./.lake/build/bin/genSelfhostTables > .scratch/genH.log 2>&1
echo "gen rc=$?"
git status --porcelain -- selfhost/Tables.wiz selfhost/Builtin.wiz selfhost/Protected.wiz selfhost/Natives.wiz selfhost/Runtime.wiz | head -8
./.lake/build/bin/tests "=selfhost" > .scratch/group-selfhost-H.log 2>&1
echo "selfhost rc=$? pass=$(grep -ac '✓' .scratch/group-selfhost-H.log) fail=$(grep -ac '✗' .scratch/group-selfhost-H.log)"
grep -a -m1 -A16 '✗' .scratch/group-selfhost-H.log | cut -c1-160
