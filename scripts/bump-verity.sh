#!/usr/bin/env bash
# Usage: scripts/bump-verity.sh <40-hex upstream verity commit>
#
# Moves the Verity pin to that commit, then runs scripts/gates.sh:
#   1. rewrites the full and short SHA in lakefile.lean and README.md;
#   2. deletes .lake/packages/verity and runs `lake update verity` (a package tree
#      deduplicated by `turbo-lean worktree-dedup` is not a valid git checkout, so
#      updating it in place fails);
#   3. when turbo-lean is installed, restores the build from its cache;
#   4. runs scripts/gates.sh.
# Prints the lines that name the old pin's PRs, which need a human edit, and the gate
# failures, if any. Exit 0 when the gates pass. Set LAKE_ARTIFACT_CACHE etc. beforehand
# to use the Lake artifact cache.
set -uo pipefail

new=${1:-}
if ! [[ $new =~ ^[0-9a-f]{40}$ ]]; then
  echo "usage: $0 <40-hex verity commit>" >&2
  exit 2
fi
cd "$(dirname "$0")/.."

old=$(grep -A1 '^require verity' lakefile.lean | grep -oE '[0-9a-f]{40}')
if [ -z "$old" ]; then
  echo "no 40-hex verity pin found in lakefile.lean" >&2
  exit 1
fi
if [ "$old" = "$new" ]; then
  exit 0
fi

sed -i "s/$old/$new/g; s/${old:0:9}/${new:0:9}/g" lakefile.lean README.md

rm -rf .lake/packages/verity
if ! lake update verity >/dev/null 2>&1; then
  echo "lake update verity failed" >&2
  exit 1
fi
if command -v turbo-lean >/dev/null; then
  turbo-lean worktree-dedup --project-dir . >/dev/null 2>&1
  turbo-lean build --project-dir . >/dev/null 2>&1
fi

echo "pin ${old:0:9} -> ${new:0:9}; review the PR list in:"
grep -n "${new:0:9}" lakefile.lean README.md

exec scripts/gates.sh
