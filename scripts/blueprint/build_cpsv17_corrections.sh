#!/usr/bin/env bash
# Build the author-facing CPSV17 corrections note and its source references.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
bash scripts/blueprint/generate_paper_aux.sh 1606.00608
mkdir -p build/cpsv17-corrections
cd docs/paper-gaps
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -outdir="$ROOT/build/cpsv17-corrections" cpsv17_corrections.tex
