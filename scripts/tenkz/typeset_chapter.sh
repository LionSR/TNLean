#!/bin/sh
# Typesets chapters of the blueprint as in print, without the rest of it:
#     scripts/tenkz/typeset_chapter.sh OUT ch03_single [ch04_x ...]   writes  OUT/chapter.pdf
# References to other chapters are printed as ?? .  Messages about the formulas with tensor networks are shown.
# TENKZ is a checkout of tenkz; without it the pinned one of  fetch_tenkz.py  is taken.
set -e
root=$(cd "$(dirname "$0")/../.." && pwd)
out=$1; shift
mkdir -p "$out"; out=$(cd "$out" && pwd)
tenkz=$(cd "${TENKZ:-$root/.deps/tenkz}" && pwd)
printf '\\input{chapter/%s}\n' "$@" >"$out/chosen.tex"
printf '%s\n' '\def\blueprinttitle{Chapter}\def\blueprintcontent{chosen}\input{print}' >"$out/chapter.tex"
export TEXINPUTS="$out:$root/blueprint/src:$tenkz/tex/tenkz//:$tenkz/v2/tex//:"
cd "$out"
run() { "$1" -interaction=nonstopmode "$2" >run.log || true; }
rm -f chapter-tn*
run xelatex chapter.tex
grep -E -A4 '^!' run.log | head -30 || true
for formulas in chapter-tn*.tnm; do
  [ -f "$formulas" ] || continue
  run lualatex "$formulas"; run lualatex "$formulas"
  grep -E -A6 '^!|tenkz2 Warning|Overfull .hbox' run.log | sed "s/^/$formulas: /" | head -40 || true
done
run xelatex chapter.tex; run xelatex chapter.tex
grep -E -A4 '^!|No file .*tn|Output written' run.log
