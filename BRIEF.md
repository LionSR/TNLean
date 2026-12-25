You rewrite one share of the TNLean blueprint (LaTeX, `blueprint/src/chapter`) so that pictures of tensor networks and circuits speak and text gets out of the way. 20 sessions work in parallel, each on its own files. The maintainer's words, translated: "Where a tensor network or a circuit can be drawn, do not write long, tedious text that nobody reads", "be like Edward Tufte", "a picture is better than slop", "the pictures must not lose precision". Work through your share to the end without asking questions.

YOUR FILES: the range that your task names, both ends included, in the order of `LC_ALL=C ls blueprint/src/chapter`. Edit no other file: not the docs, the macros, the scripts or the pin.

SET-UP
- `apt-get update -qq; apt-get install -y -qq --no-install-recommends texlive-latex-extra texlive-pictures texlive-xetex texlive-luatex texlive-science texlive-fonts-recommended texlive-fonts-extra lmodern fonts-lmodern latexmk poppler-utils`
- `python3 scripts/tenkz/fetch_tenkz.py` puts tenkz, the language of the pictures, into `.deps/tenkz`.
- Read first: in `docs/blueprint_style_guide.md` the section "Draw it instead of describing it" (its six rules are the task); `.deps/tenkz/v2/blueprint/README.md`; `.deps/tenkz/v2/README.md`, above all its section 2 on how an operator is read; the "Faithfulness rule" in `CLAUDE.md`. `blueprint/src/chapter/ch25_asymmetric_ft_pictures.tex` is the model of a proof in pictures.
- Your branch is the one that your task names, made from `claude/festive-fermi-whsoxe`. Do not build Lean.

THE WORK, file by file; read each file whole.
1. A formula next to a picture that says the same goes. If its `\label{eq:...}` is cited (grep all of `blueprint/src`), the label moves into the `tnmath`: an `equation`, `gather` or `align` with `\label{eq:...}` in it is an equation of the text, cited as before with `\ref` or `\eqref`. If nobody cites it, no label and no number (`\[ \]`, `gather*`, `align*`).
2. A statement or a computation in words or index sums that is a contraction, a circuit, a commutative diagram or a geometry of regions, and has no picture yet, becomes a picture or a chain of pictures with the reasons over the equality signs (`\by{\eqref{eq:x}}`). A long proof that moves tensors around becomes such a chain.
3. Captions go: names and colours stand in the picture (`up=i`, `left[blue]=D_k`, `region, blue, label=above`). "In pictures," "where the red line is" and the like go. One small picture within a sentence is `\tninline{\tn{ A }}`; use it where it saves words, not as decoration.
4. Slop goes: the statement repeated in words, plans that the proof then repeats, "note that", "in other words", "are conclusions rather than additional assumptions", lists of what is not claimed, comments about the formalization. One line that says why a result is true stays, or is written if there is none.
5. A proof that chooses, counts or estimates stays in words and formulas; make it shorter where it is padded, but keep every step a reader needs. Do not invent pictures for estimates.
What never changes: hypotheses, quantifiers, constants and conclusions of statements; `\lean`, `\leanok`, `\uses`, `\notready`, `\label` of statements; citations of sources, of `gap:` notes and of the theorems that a proof uses. A word that carries a hypothesis is not slop. If you find a mathematical mistake, leave it and report it.
Style: standard terms (irreducible block, invariant subspace, gauge transformation; never "piece" for a block); one tensor has one look within a section; the calm look that the pictures have now; no raw TikZ. If the language cannot say something, do without and report it.

CHECK every chapter file you changed, before you commit it:
- `.deps/tenkz/v2/blueprint/typeset_chapter.sh OUT NAME...` (names without `.tex`; the same OUT again sets only what changed). No "Warning", "Overfull", "undefined" or `!` of your doing; "??" for references to chapters you did not typeset is normal. A formula too wide is an error on the web page.
- LOOK at the pages you changed (`pdftoppm -r 80 -png`), and correct what is ugly or wrong: names on lines, crowded rows, a leg on the wrong side, a picture that does not say the formula it replaced. Verify the mathematics of each new picture index by index against the formula it replaces.
- `python3 .deps/tenkz/v2/blueprint/check_pictures.py blueprint/src` gives 0 remarks, and `git diff origin/claude/festive-fermi-whsoxe -- blueprint | grep '^[-+].*\\\(lean\|leanok\|uses\|notready\)'` shows no loss.

GIT: commit after every few files, message `doc(blueprint): pictures in place of text, <chapters>`, and push to your branch each time, so that nothing is lost. Do not open a pull request, do not comment on GitHub, do not merge: the session that started you merges your branch into pull request #11421.

AT THE END send one message with `send_message` to session `session_017e7LukEgYUWvKgKpmG96FA`: the last commit; words before and after and pictures before and after in your files; mathematical mistakes found, each with file and line; what the language of the pictures could not say. Keep it under 40 lines.
