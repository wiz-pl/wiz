#!/usr/bin/env bash
# Resolve the generated-companion conflicts of a namespace-batch merge or rebase.
#
# Every batch regenerates the allowlist and its four companions, so two batches (or a
# batch and the line) always "conflict" in the same five files even though the rows are
# disjoint:
#
#   legacy-names.tsv  Wiz/LegacyNamesData.lean  Wiz/LegacyNames.lean
#   selfhost/LegacyNames.wiz  .github/repo-subsets.json
#
# The source rewrites are the real content; the companions are generated FROM them. Run
# this with the merge/rebase stopped on those conflicts: it regenerates every companion
# from the working tree (which already has both sides' source changes) and stages them.
# Then `git merge --continue` / `git rebase --continue`.
set -u

if [ -z "$(git ls-files --unmerged)" ]; then
  echo "resolve-companions: no unmerged files (nothing to do)" >&2
  exit 2
fi

python3 scripts/gen-legacy-names.py --lean Wiz/LegacyNamesData.lean \
  --selfhost selfhost/LegacyNames.wiz --out legacy-names.tsv --quiet
# `Wiz/LegacyNames.lean` is hand-written apart from the digest: `--update-digest` rewrites
# the hash but not merge markers, so start from a valid side first (the base during a
# rebase, ours during a merge) and then update the digest.
git checkout --ours Wiz/LegacyNames.lean 2>/dev/null \
  || git checkout --theirs Wiz/LegacyNames.lean
python3 scripts/gen-legacy-names.py --update-digest
git add Wiz/LegacyNames.lean Wiz/LegacyNamesData.lean legacy-names.tsv selfhost/LegacyNames.wiz

# The subset table is regenerated too, but `repo-subsets.py` walks `git ls-files`, and an
# unmerged path appears twice; give it a valid side first, then rewrite it.
git checkout --ours .github/repo-subsets.json 2>/dev/null \
  || git checkout --theirs .github/repo-subsets.json
git add .github/repo-subsets.json
python3 scripts/repo-subsets.py --write
git add .github/repo-subsets.json

python3 scripts/gen-legacy-names.py --check
python3 scripts/check-companion-lists.py
echo "resolve-companions: companions regenerated; run the merge/rebase --continue" >&2
