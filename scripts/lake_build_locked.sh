#!/usr/bin/env bash
# Run `lake build ARGS` after fetching Mathlib's prebuilt artifacts, or any COMMAND after `--`,
# under one lock shared by all worktrees of the repository:
#   scripts/lake_build_locked.sh [ARGS...]
#   scripts/lake_build_locked.sh -- COMMAND [ARGS...]
set -euo pipefail
cd "$(dirname "$0")/.."

if [ "${TNLEAN_LAKE_LOCK_HELD:-}" != 1 ]; then
  # The open descriptor keeps the lock for the final process and its children.
  exec 9<>"$(git rev-parse --path-format=absolute --git-common-dir)/tnlean-lake-cache.lock"
  python3 -c 'import fcntl; fcntl.flock(9, fcntl.LOCK_EX)'
  export TNLEAN_LAKE_LOCK_HELD=1
fi

if [ "${1:-}" = -- ]; then
  shift
  exec "$@"
fi

lake exe cache get
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean || {
  echo "Mathlib's prebuilt artifacts are missing; not building Mathlib from source." >&2
  exit 1
}
exec lake build "$@"
