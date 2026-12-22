#!/usr/bin/env bash
# The source-level policies of the library, for PR CI, Nightly CI and local use.
# Every check runs; the script fails if one of them does.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
status=0

python3 scripts/generate_import_aggregators.py --check || status=1
python3 scripts/check_import_layers.py || status=1
# docbuild/ shares the root package directory, so its manifest must pin the
# same revisions or the weekly API docs build checks out stale ones.
python3 scripts/check_docbuild_manifest.py --root . || status=1

# At most 1000 lines per Lean file; the generated root aggregator is exempt.
long="$(git ls-files -z -- '*.lean' ':!TNLean.lean' | xargs -0 wc -l \
  | awk '$1 > 1000 && $2 != "total" {print "::error file=" $2 "::" $1 " lines; split the module by mathematical content (limit 1000)."}')"
if [ -n "$long" ]; then
  echo "$long"
  status=1
fi

# No Lean test fixtures (per-theorem axiom printouts and the like); see
# docs/project_conventions.md.
fixtures="$(git ls-files -- TNLeanTest)"
if [ -n "$fixtures" ]; then
  echo "::error::No Lean test fixtures (docs/project_conventions.md): ${fixtures//$'\n'/ }"
  status=1
fi

exit $status
