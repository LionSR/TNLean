#!/usr/bin/env bash
# Build the focused FT--MPS blueprint volume (ch01_intro through ch12_symmetry and
# the three symmetry-protected topological phase chapters) as
# blueprint/print/print12.pdf.
#
# Run after `texra-blueprint bbl` (which refreshes src/references.bib).
# The blueprint sources are copied to a temporary directory and the dedicated
# FT--MPS entry point is built there, so the checked-out blueprint directory is
# never modified; only the gitignored
# blueprint/print/print12.pdf artifact is written back.
#
# The introduction's forward references to later chapters are guarded by
# \ifftmpsvolume (see blueprint/src/macros/common.tex), so the focused volume
# renders no "??" in its prose. Dependency-graph annotations (\uses/\proves)
# into dropped chapters remain invisible vphantom references; the full PDF
# stays the authoritative version.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
WORK_DIR="$(mktemp -d)"
trap 'rm -rf "$WORK_DIR"' EXIT

echo "==> Copying blueprint sources..."
mkdir -p "$WORK_DIR/blueprint/src" "$WORK_DIR/.deps/tenkz/tex"
cp -R "$REPO_ROOT/blueprint/src/." "$WORK_DIR/blueprint/src/"
rm -rf "$WORK_DIR/blueprint/src/.tenkz_svg_cache"
if [ -z "${TENKZ_ROOT:-}" ]; then
  python3 "$REPO_ROOT/scripts/tenkz/fetch_tenkz.py"
fi
TENKZ_TEX="$(PYTHONPATH="$REPO_ROOT/scripts" python3 -c \
  'from tenkz_paths import tenkz_tex; print(tenkz_tex())')"
cp -R "$TENKZ_TEX" "$WORK_DIR/.deps/tenkz/tex/tenkz"

# Verify that the dedicated router contains the exact focused-volume chapter
# sequence, in order and without duplicates.
echo "==> Checking the FT--MPS chapter router..."
expected="ch01_intro
ch02_mps
ch03_single
ch06_qpf
ch07_spectral
ch08_wielandt
ch09_canonical
ch10_bnt
ch11_fundamental_theorem_proof
ch12_symmetry
ch12_symmetry_spt_chapter
ch12_symmetry_spt_virtual_paths_chapter
ch12_symmetry_spt_compact_limits_chapter"
kept="$(grep '^[[:space:]]*\\input{chapter/' \
  "$WORK_DIR/blueprint/src/content_ft_mps.tex" \
  | sed -E 's|.*chapter/([^}]+).*|\1|')"
if [ "$kept" != "$expected" ]; then
  echo "::error::Active chapters do not match the focused-volume router; got:"
  echo "$kept"
  exit 1
fi

# The copied, tracked latexmkrc supplies the shared string-pool budget. Select
# the XeLaTeX route explicitly, with the same flags as the complete volume.
echo "==> Building with latexmk (XeLaTeX)..."
(cd "$WORK_DIR/blueprint/src" \
  && TENKZ_ROOT="$WORK_DIR/.deps/tenkz" \
     latexmk -pdfxe -pdfxelatex='xelatex -synctex=1 %O %S' \
       -interaction=nonstopmode print_ft_mps.tex)

mkdir -p "$REPO_ROOT/blueprint/print"
cp "$WORK_DIR/blueprint/src/print_ft_mps.pdf" \
  "$REPO_ROOT/blueprint/print/print12.pdf"
echo "==> Wrote blueprint/print/print12.pdf (focused FT--MPS volume)"
