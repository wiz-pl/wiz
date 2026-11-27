set -u
# Build the generator with the libraryKinds fix and regenerate the checked-in tables.
# The selfhost programs read `selfhost/Tables.wiz`, so this is the whole effect of the fix;
# the tests binary need not relink.
mkdir -p .scratch
lake build genSelfhostTables > .scratch/genbuildK.log 2>&1
echo "build rc=$?"
tail -3 .scratch/genbuildK.log
./.lake/build/bin/genSelfhostTables > .scratch/genTables.log 2>&1
echo "gen rc=$?"
git status --porcelain -- selfhost/Tables.wiz selfhost/Builtin.wiz selfhost/Protected.wiz selfhost/Runtime.wiz selfhost/Natives.wiz | head -8
echo "antiquot rules in Tables.wiz: $(grep -c 'antiquot' selfhost/Tables.wiz)"
