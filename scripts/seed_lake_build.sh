#!/usr/bin/env bash
# Give a fresh worktree the .lake of a built one, as a copy-on-write clone:
#   scripts/seed_lake_build.sh TARGET_WORKTREE [SOURCE_WORKTREE]
# SOURCE_WORKTREE defaults to the primary worktree. TNLean's own build is taken along only
# when both worktrees are at the same commit.
set -euo pipefail
target="$(cd "${1:?usage: seed_lake_build.sh TARGET_WORKTREE [SOURCE_WORKTREE]}" && pwd -P)"
cd "$(dirname "$0")/.."
source="$(cd "${2:-$(git worktree list --porcelain | sed -n '1s/^worktree //p')}" && pwd -P)"

[ ! -e "$target/.lake" ] || { echo "$target already has .lake" >&2; exit 1; }
for input in lean-toolchain lake-manifest.json lakefile.toml; do
  cmp "$source/$input" "$target/$input"
done

# No build may write to the source while it is cloned.
if [ "${TNLEAN_LAKE_LOCK_HELD:-}" != 1 ]; then
  exec 9<>"$(git rev-parse --path-format=absolute --git-common-dir)/tnlean-lake-cache.lock"
  python3 -c 'import fcntl; fcntl.flock(9, fcntl.LOCK_EX)'
fi

clone=(cp -R --reflink=auto)
[ "$(uname -s)" != Darwin ] || clone=(/bin/cp -cR)
staging="$(mktemp -d "$target/.lake.seed.XXXXXX")"
trap 'rm -rf "$staging"' EXIT
"${clone[@]}" "$source/.lake/packages" "$staging/packages"
if [ "$(git -C "$source" rev-parse HEAD)" = "$(git -C "$target" rev-parse HEAD)" ]; then
  "${clone[@]}" "$source/.lake/build" "$staging/build"
fi
mv "$staging" "$target/.lake"
echo "Cloned $source/.lake into $target/.lake"
