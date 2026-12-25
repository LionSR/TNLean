# Blueprint

This directory contains the mathematical blueprint for TNLean.  The blueprint is
the reader-facing account of the formalization: it states the definitions,
lemmas, and theorems in mathematical language and links them to the
corresponding Lean declarations with `\lean{...}` and `\leanok` tags.

## Layout

- `src/` contains the LaTeX source.
- `src/chapter/` contains one file per chapter.
- `src/content.tex` is the chapter router for the full Tensor Network Theory
  blueprint.
- `src/content_ft_mps.tex` contains the separate Fundamental Theorem of Matrix
  Product States volume, comprising the tensor-network chapters through
  Symmetries and String Order.
- `src/print_ft_mps.tex` is the PDF entry point for that FT--MPS volume.
- `src/macros/` contains blueprint-specific macros and diagram commands.
- `src/references.bib` is the blueprint bibliography.
- `print/` and `web/` are generated outputs.

## Build and Check

Run these commands from the repository root:

```bash
lake build
python3 scripts/tenkz/fetch_tenkz.py
cd blueprint
leanblueprint checkdecls
leanblueprint pdf
leanblueprint web
```

`leanblueprint checkdecls` should be run after adding or changing `\lean{...}`
tags.  The PDF and web builds regenerate `blueprint/print/` and
`blueprint/web/`.
They need `xelatex`, `lualatex` and `pdftocairo`: formulas with tensor
networks are set by LuaLaTeX, see `.deps/tenkz/v2/blueprint/README.md`.

Build the separate FT--MPS volume from the repository root:

```bash
./scripts/blueprint/build_blueprint_ch01_12.sh
```

This writes `blueprint/print/print12.pdf`, containing the focused FT--MPS
volume. The full build remains at `blueprint/print/print.pdf`.

## Writing Conventions

Blueprint prose should be mathematical prose.  Avoid Lean-specific explanations
in visible text; the `\lean{...}` tag supplies the link to the formal
declaration.  Maintainer notes about proof status, local formalization choices,
or paper-gap documents should be written as LaTeX comments unless they are part
of the mathematical statement being presented to readers.

When a result is claimed to formalize a source theorem, the blueprint statement
must match the source hypotheses.  If the current Lean theorem has extra
hypotheses, the source theorem should not be marked as fully formalized until a
source-faithful statement exists.

The detailed style rules are in:

- `docs/blueprint_style_guide.md`
- the `lean-conventions` skill (prose_style, MATHLIB_doc references)

## Figures for external notes

`src/figures/<name>.tex` holds tensor-network displays in version 1 of tenkz,
which external documents (diagrammatic notes on the source papers) typeset with
`\tnfigure{<name>}` after `\usepackage{tnleanfigures}`. The chapters no longer
use them: their pictures are formulas of tenkz 2 in the text itself.
`src/figures/README.md` states the contract of a figure file, and the header of
`src/tnleanfigures.sty` what a document needs. CI runs `tenkz_lint` on them.
