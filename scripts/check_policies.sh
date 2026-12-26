#!/usr/bin/env bash
# The source-level policies of the library, for CI and local use. Every check runs; the
# script fails if one of them does. With --fix it first rewrites the root import file.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
status=0
fail() { echo "::error::$1"; status=1; }

# TNLean.lean imports every module outside Archive.
root="$(sed '/^public import /,$d' TNLean.lean
  find TNLean -name '*.lean' -not -path 'TNLean/Archive/*' |
    sed -e 's/\.lean$//' -e 's|/|.|g' -e 's/^/public import /' | LC_ALL=C sort)"
[ "${1:-}" != --fix ] || printf '%s\n' "$root" > TNLean.lean
diff TNLean.lean <(printf '%s\n' "$root") ||
  fail "TNLean.lean does not import every module; run scripts/check_policies.sh --fix"

python3 scripts/check_import_layers.py || status=1

long="$(find TNLean -name '*.lean' -exec awk 'FNR == 1001 { print FILENAME }' {} +)"
[ -z "$long" ] || fail "Split these modules by mathematical content (limit 1000 lines): ${long//$'\n'/ }"

# docbuild/ shares the root package directory, so it must pin the same revisions.
[ -z "$(comm -23 <(grep '"rev"' lake-manifest.json | sort) \
                 <(grep '"rev"' docbuild/lake-manifest.json | sort))" ] ||
  fail "docbuild/lake-manifest.json pins other revisions than lake-manifest.json"

exit $status
