#!/usr/bin/env bash
# Build the Lean modules changed since BASE (default origin/main). Fails on an error, on a
# warning in a changed module, and on a changed module that takes 50 seconds or more to
# compile. The modules that import the changed ones are left to the nightly build.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
modules="$(git -c core.quotePath=false diff --merge-base --name-only --no-renames \
  --diff-filter=AM "${1:-origin/main}" -- 'TNLean/*.lean' ':!TNLean/Archive' |
  sed -e 's/\.lean$//' -e 's|/|.|g' | tr '\n' ' ')" || exit 1
[ -n "$modules" ] || { echo "No changed module."; exit 0; }

log="$(mktemp)"
trap 'rm -f "$log"' EXIT
# shellcheck disable=SC2086 # one argument per module
lake build $modules 2>&1 | tee "$log" || exit 1
# Lake reports a job as `⚠ [12/345] Built TNLean.Some.Module (6.7s)`.
awk -v modules="$modules" '
  function report(text) { print "::error file=" file ".lean::" text; bad = 1 }
  BEGIN { n = split(modules, list, " "); for (i = 1; i <= n; i++) changed[list[i]] }
  $3 ~ /^(Built|Replayed)$/ && $4 in changed {
    file = $4; gsub(/\./, "/", file)
    if ($1 == "⚠") report("compiles with warnings; see the build log")
    if ($5 ~ /^\([0-9.]+s\)$/ && substr($5, 2) + 0 >= 50) report("took " $5 " to compile (limit 50 s)")
  }
  END { exit bad }' "$log"
