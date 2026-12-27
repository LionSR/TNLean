# Blueprint Style Guide & Lessons Learned

## Core Philosophy
The blueprint links the mathematics to its Lean formalization. A reader should be able to read a blueprint entry and immediately understand the corresponding Lean declaration. Conversely, someone reading the Lean code should find the blueprint proof sketch faithful to what the code actually does.

## General Principles
1. **Blueprint ↔ Lean must match.** Every `\lean{X}` tag must correspond to an actual Lean declaration. Every proof agrees with the Lean proof and says its idea in a few words; it does not retell the verification ([below](#proofs-are-short-and-agree-with-lean)).
2. **Standalone document.** `blueprint/` carries its own preamble, prose
   macros, bibliography, and build entry points, using the companion
   [tenkz](https://github.com/LionSR/tenkz) package pinned from `tenkz.toml`.
3. **Mathematical language only — zero Lean jargon.** See the `lean-conventions` skill's prose_style reference, Section 1, for the full rule and examples; in short, the `\lean{...}` tag is the link, the body text is standard mathematics.
4. **No filler prose.** Only precise definitions, theorem statements, and proof sketches. No "this is important because..." or "the transfer map governs the spectral theory...".
5. **Cite non-trivial things.** Basic definitions (MPS tensor, MPV) don't need citations. Important results and non-obvious definitions should cite the source paper.
6. **Don't invent terminology or notation.** Don't create ad-hoc notation like `⟨·,·⟩^ip` when standard notation exists. Don't name things that the literature doesn't name. If Lean calls it `IsInjective`, the blueprint says "injective" — not "Condition C1".
7. **Do not use external theorem numbers as titles.** Theorem, lemma, and
   definition headings should name the mathematical content. Put external
   numbering in the body with a full citation, e.g.
   `This is \cite[Theorem~4.1]{...}`. Do not write headings such as
   `Theorem 4.1` unless the source is also named and the title remains
   mathematically descriptive.
8. **Choose the environment by mathematical role, not by Lean keyword.** Use
   `\begin{theorem}` only for the results a chapter exists to prove, the ones
   a reader would cite; `\begin{corollary}` for direct consequences of such a
   theorem, such as versions with explicit or sharper constants; and
   `\begin{lemma}` for every supporting result. Most chapters have one to
   three theorems. Lean declares nearly everything with `theorem`, so the
   Lean keyword says nothing about the role. Never use
   `\begin{proposition}`. New labels use the prefix of their environment
   (`thm:`, `lem:`, `cor:`, `def:`). Labels are stable anchors of the web
   pages and are cited from other files, issues and campaign boards, so an
   entry whose environment changes keeps its existing label; update the
   word in prose references (`Lemma~\ref{...}`) instead. Immediate
   projections and accessor lemmas may share the parent entry as described
   below.
   Each chapter opens with a paragraph that says, in ordinary words, what the
   chapter proves and names its theorems, and the chapter title says what is
   proved rather than listing construction names.
9. **Do not put prose quantifiers at the edge of displayed equations.** Avoid
   `\qquad \text{for all ...}` and similar tails in displays. State the
   quantifier in the surrounding sentence, or use mathematical quantifier
   notation when it is part of the formula. See the skill's prose_style
   reference for the full rule and examples.
10. **Paper source first.** When a theorem, lemma, or proof sketch formalizes a
    cited result, compare against the paper source before introducing local names.
    Use the source notation and display the defining equations whenever possible.
    If Lean proves an auxiliary reformulation, state the source result first.
    Put maintainer-only proof-status notes in LaTeX comments, not displayed
    mathematical prose. The explicit proof-status markers in the skill's prose_style reference
    are for Lean docstrings and comments, not blueprint-visible paragraphs.
11. **Proofs are carried by formulas.** For mathematical proof sketches,
    especially tensor-network and overlap arguments, state the main equations
    explicitly instead of replacing them by verbal paraphrase. Short equations
    should usually be inline with `$...$`; use displayed equations only when the
    expression is long or when several implications must be compared. Avoid
    long paragraphs whose only mathematical content is described in words.
12. **Display selectively; cite displayed equations with `\ref`, not
    words.** Keep a short, single-step formula inline with `$...$` when it reads
    naturally in the sentence and is not cited elsewhere. Do not promote a
    thin conclusion to a numbered display merely to assign it a label. Retain
    a display for a long formula, a central definition or identity, several
    cases or conditions, or a genuine derivation. Use `align` for every retained
    display, including a single-line display; do not introduce new `equation`,
    `gather`, `multline`, or bare `\[...\]` environments.

    If prose points back to a displayed equation — in the same proof, a later
    proof, or another chapter — give it a concise
    `\label{eq:<chapter-prefix>_...}` and cite it with plain `\ref`, never
    `\eqref`: write `(\ref{eq:foo_bar})` or
    `Substituting~(\ref{eq:foo_bar}) into...`. This concise parenthesized form
    avoids repeating the word “equation.” Replace positional phrases such as
    "the preceding identity", "the equation above", "the first displayed
    identity", and "the two equations above" with explicit references. The
    same rule applies across chapters: cite the earlier equation label rather
    than describing its position or restating its number.
    - **Keep labels concise.** `eq:<chapter-prefix>_<two-to-four-word gist>`
      (e.g. `eq:ph_boundary_scaled`, not
      `eq:ph_boundary_crossing_scaled_boundary_equal_via_intermediate_step`).
      Reuse the surrounding entry's own label as the prefix gist rather than
      re-describing the whole statement; drop words already implied by the
      chapter prefix.
    - **Keep aligned derivations dense.** A short equality chain such as
      `$a=b=c=d$` should normally occupy one aligned line, not four lines with
      one equality per line. Break a derivation across lines only when the
      intermediate expressions are long, independently referenced, or require
      separate explanation. If a display carries several logically distinct
      equations, give each its own aligned line rather than joining them with
      `\qquad` or commas. Give a line its own `\label{}` only when that line is
      independently cited. References to a different earlier display must use
      its label.

## Proofs Are Short and Agree With Lean
The complete proof is one click away: every statement links to its declaration in Lean. The proof in the blueprint is for the
reader who wants to know **why** the statement is true. It gives the idea, the decisive formula or estimate, and the lemmas
that it uses, and nothing else. Beside its formulas and pictures most proofs need no more than 25 words. Above 60, the text
retells the verification: cut it, draw it, or state a step as a lemma of its own.

What does not go into a proof:

- the statement once more, the plan of the proof, "this proves the lemma";
- a formula told in words, before or after the formula;
- what the reader does in the head: linearity, cyclicity of the trace, the unfolding of a definition, a finite sum in another
  order, the base case or the converse when nothing happens in it, positivity of a denominator, nonempty index sets;
- "Lemma A gives $X$. Lemma B gives $Y$. Combining these, $Z$." It is "By Lemmas A and B, $Z$."

What it says agrees with Lean:

- **Name the lemmas used**, by `\ref`, and list them in `\uses`. "Standard argument" is not a reason; nor are "clearly",
  "routine" and "straightforward".
- **Say the real idea.** If Lean does induction on the word `w`, the text does too. A step that Lean closes with `simp` is not
  mentioned.
- **Keep the numbers.** Constants, exponents, the choice of a parameter and the cases stand in the text, for they are the proof
  of an estimate.
- **`\uses` in proofs must be accurate.** Only list what the proof actually uses, not what the statement mentions. If the proof uses `lem:eval_word_gauge` but the statement mentions `def:gauge_equiv`, the proof's `\uses` should list the lemma, not the definition (unless the proof also directly unfolds the definition).
- **Do not present local auxiliary routes as source mathematics.** If a proof uses
  a formal auxiliary lemma not stated in the cited source, name the mathematical
  assertion it proves. Put maintainer-only proof-status notes in LaTeX comments.
  Do not introduce visible note labels such as `Formalization note.` in
  blueprint prose.
  If the auxiliary route is no longer used by the checked proof, delete the entry
  rather than keeping an unmotivated theorem-like statement in the blueprint.
- **Write tensor-network proofs with equations.** When a tensor-network proof
  applies injectivity, inserts a boundary tensor, or compares two contractions,
  introduce notation such as $P_i$, $\mathcal C_I$, or $X$ and write the
  implication being used. A sketch like "apply injectivity twice" is not enough
  when the paper proof distinguishes regions, boundaries, or inserted matrices.
  Display the sequence of equalities or kernel implications that carries the
  argument.

## Notation Consistency
Notation must be **internally consistent** across the entire blueprint and **close to what the Lean code expresses**:

- Use `$...$` for inline mathematics in new blueprint prose. Do not mix `$...$`
  and `\(...\)` inside a newly edited paragraph; when touching an existing
  paragraph, prefer converting the local inline math to `$...$`.

- **Indices**: 0 to d−1 (matching `Fin d` in Lean), not 1 to d
- **Word evaluation**: $A^w$ for a word $w = (i_1, \ldots, i_L)$. The result is $A^{i_1} \cdots A^{i_L} \in \MN{D}$.
- **Word length**: $|w|$, never $L$ unless $L$ is a fixed blocking length in context.
- **MPV vector**: $\ket{V^{(N)}(A)}$ for the full ket vector.
- **MPV component**: $V^{(N)}(A)_\sigma = \tr(A^{i_1} \cdots A^{i_N})$ for a single coefficient.
- **Overlap**: $O_{AB}(N) = \sum_\sigma V^{(N)}(A)_\sigma \, \overline{V^{(N)}(B)_\sigma}$.
- **Inner product**: $\braket{V^{(N)}(A)}{V^{(N)}(B)}$ using the standard braket macro (conjugate-linear in first argument).
- **Transfer map**: $\E_A(X) = \sum_i A^i X (A^i)^\dagger$.
- **Blocked tensor**: $A^{[L]}$ with $(A^{[L]})^{(i_1,\ldots,i_L)} = A^{i_1} \cdots A^{i_L}$.
- **Flattened word**: $\widetilde{w}$ for a word in the original alphabet obtained by decoding blocked indices.
- **Canonical form scaling**: $\mu_k$ for the scaling factors, $A^i = \bigoplus_k \mu_k A_k^i$.
- **System size**: $N$ (reserved). **Blocking length**: $L$ or $L_0$.
- **Collections**: curly brackets `\{A^i\}_{i=0}^{d-1}`, not parentheses.
- **DeclareMathOperator subscripts**: always use braces: `\spn_{\C}` not `\spn_\C`.
- **Macros** (in `macros/common.tex`): `\C`, `\R`, `\N`, `\Z`, `\E`, `\Id`, `\MD`, `\MN{D}`, `\GL`, `\tr`, `\spn`, `\ket{·}`, `\bra{·}`, `\braket{·}{·}`, `\ketbra{·}{·}`, `\mc{·}`

## Prose conventions, banned language, and "no Lean jargon"

The rules for prose tone, the no-Lean-jargon-in-blueprint requirement, and the full
banned-language tables (software-engineering jargon and LLM writing patterns) live
in their own document:

> **See the `lean-conventions` skill's prose_style reference
> ([texra-ai/texra-lean-skills](https://github.com/texra-ai/texra-lean-skills))
> for the authoritative prose style guide, and
> [`project_conventions.md`](project_conventions.md) for the TNLean addenda.**

That document covers:

1. **No Lean jargon in the leanblueprint** — the `\lean{...}` tag is the link to
   the formalization; blueprint prose must read as standard mathematics with no
   Lean identifiers, namespaces, or tactic syntax.
2. **Banned software-engineering terms → replacements** (e.g. "pipeline",
   "boilerplate", "wrapper", "hook", "API" / "endpoint" in prose, "utility" /
   "helper" as nouns).
3. **Banned LLM writing patterns → replacements** (e.g. "leverage", "delve into",
   "tapestry", "shed light on", "testament to", filler "moreover" / "furthermore").
4. **Additional rules** about `Assembly`/`Pipeline` grandfathering, Lean section
   naming, and definitions-vs-theorems.

These rules apply to ALL reader-facing text — blueprint `.tex` files AND Lean
docstrings, sectioning comments, and `section`/`namespace` names. No CI workflow
checks them.

## `\uses` Dependency Guidelines
- **Statement `\uses`**: list only what's needed to *state* the result (typically definitions of the objects involved). Keep minimal — transitive deps are automatic.
- **Proof `\uses`**: list only what the proof *actually calls*. If the Lean proof uses `lem:eval_word_gauge`, list it. Don't list `def:gauge_equiv` unless the proof unfolds that definition.
- **Never self-reference**: a proof's `\uses` must NOT include the label of the theorem it proves.
- **Hypotheses vs definitions**: If a Lean lemma takes a pointwise hypothesis (like `∀ i, B i = X * A i * X⁻¹`) rather than a bundled structure (like `GaugeEquiv A B`), the blueprint statement's `\uses` should NOT list the bundled definition — the lemma is more general than that.

## Blueprint Structure
- `content.tex` is a router: `\input{chapter/ch01_intro}` etc.
- Each chapter is a separate file in `chapter/`
- The `chNN_` prefix is a stable subject identifier, not the chapter's displayed
  position.  The order of the `\input` commands in the relevant content router
  determines the order in the book; do not renumber existing chapter files when
  that order changes.
- Definitions and results are numbered within the smallest displayed division:
  within a subsection when one is present, and otherwise within the section.
  Thus an entry in Subsection 22.4.4 is numbered `22.4.4.n`, while an entry
  directly under Section 6.2 is numbered `6.2.n`.
- Do not introduce a redundant sole division. If all of a chapter lies in one
  section, remove that wrapper and promote its subsections to sections. If a
  section would contain only one subsection, promote that subsection to a
  section or remove the unnecessary subdivision.

### Main narrative and supporting appendices

The blueprint has two simultaneous obligations: its main chapters must read as
mathematics, and the complete document must retain the technical results that
connect that mathematics to the formalization. Satisfy both obligations by
keeping the mathematical narrative in the main chapters and collecting genuinely
supporting results in appendices at the end of the document.

#### What remains in the main chapters

1. Every theorem, lemma, proposition, or definition that is named in the primary
   paper or mathematical notes remains in the main text. Substantial new
   mathematical results introduced by the project also remain there.
2. Each retained result has a genuine mathematical proof or proof sketch. A
   proof consisting only of “see Appendix” is not acceptable.
3. A proof gives the central construction, the decisive equation, and the labels
   of the technical points deferred to the appendices.
4. Definitions and notation needed to understand a result appear before their
   first use. They are not deferred merely because their formal definitions are
   verbose.
5. A conceptually important intermediate lemma may remain in the main text even
   when it is not named in the source. Reader comprehension, not only the
   explicit `\uses` graph, determines whether a result belongs to the narrative.

A suitable main-text proof has the following form:

```latex
\begin{proof}
    Decompose the support of the faithful fixed point into minimal invariant
    components (Lemma~\ref{lem:app_support_compression}). Perron--Frobenius
    theory gives a positive gauge on each, and a common blocking length removes
    the periods (Proposition~\ref{prop:app_common_blocking}).
\end{proof}
```

It says why the result is true and what is verified later. Do not replace it by a vague reference to an entire appendix.

#### What may move to a supporting appendix

Supporting appendices may contain intermediate results introduced to manage
support restrictions, casts, reindexings, common dimensions, preservation under
standard constructions, routine matrix identities, and other detailed steps
that do not carry the main mathematical narrative. Long proof expansions may
also move when the main chapter retains the theorem, its proof mechanism, and
precise references to the deferred ingredients.

Do not move a result merely because Lean needs it. Do not move source-named
results, central constructions, or hypotheses needed to understand later
chapters. Before relocation, check both the transitive `\uses` graph and ordinary
`\ref` references, then read the surrounding mathematics to detect expository
dependencies that are not encoded in the graph.

#### Write appendices as mathematical appendices

Every appendix chapter corresponds to exactly one main chapter; a main chapter
may have no appendix. Appendix source file names use the parent chapter's stable
`chNN` subject identifier. Later reuse by another chapter does not change the
result's primary ownership. The displayed umbrella title is `Appendices`, and
appendix chapter titles use a mathematically descriptive
`...: supporting results` rather than `Technical complements`, in sentence
case like every other title.

An appendix is not a dump of Lean declarations or a transcription of a source
file. It must read like an appendix written by a mathematician:

1. Organize it by mathematical subject, not by Lean namespace, module, proof
   tactic, or implementation task. Use titles such as “Support compression in
   canonical reduction,” not “Auxiliary helpers” or “Lean details.”
2. Begin each appendix or section with a short statement of its purpose and the
   main results it supports, with backward references to those results.
3. Introduce notation before use and give enough local context that the argument
   can be read without reconstructing the main proof from the formal code.
4. State results at their natural mathematical level. Group immediate
   projections, equivalent formulations, and bookkeeping variants under the
   substantive parent entry according to the display hierarchy below.
5. Give the proofs as short as in a main chapter, with the important equations
   visible. Say the reason for a support restriction, reindexing, or preservation
   step; do not narrate the verification.
6. End a technical chain by stating explicitly which step of the main theorem it
   supplies. Use exact theorem and lemma references in both directions.
7. Preserve useful existing labels when moving material. Labels are global, so
   forward references from a main chapter to an appendix are valid after the
   normal repeated LaTeX compilation.

For example, an appendix section should open along the following lines:

```latex
\section{Support compression in canonical reduction}
\label{sec:app_canonical_support}

This section proves the support and reindexing results used in
Theorem~\ref{thm:canonical_block_decomposition}. The main proof explains the
irreducible decomposition; here we verify that each support reduction preserves
the associated matrix product vectors.
```

#### Full and Fundamental-Theorem/SPT builds

The repository maintains two reader-facing builds from one source of truth:

- the complete blueprint, routed by `content.tex` and built from `print.tex`;
- the focused Fundamental-Theorem/SPT volume, routed by `content_ft_mps.tex` and
  built from `print_ft_mps.tex` (or the repository build script documented
  below).

The focused volume contains the main Fundamental-Theorem and symmetry/string-
order/SPT chapters together with all supporting appendices needed by those
chapters. The complete blueprint contains the same files and adds the later
chapters and their supporting appendices. Never duplicate theorem text or
maintain build-specific copies of an appendix.

Appendices occur after the main chapters in both builds. Shared FT/SPT appendix
files must be included by both content routers, directly or through a common
appendix manifest. An FT/SPT main chapter may refer only to material included in
the focused build; this reference closure must be checked independently of the
complete build. Later chapters may use additional appendices present only in the
complete blueprint.

Every relocation must therefore pass all of the following checks:

1. the named mathematical result and an informative proof sketch remain in the
   main chapter;
2. every deferred technical claim is cited by an exact label;
3. the appendix gives a coherent, complete mathematical treatment and refers
   back to the main result it supports;
4. labels, `\lean` tags, `\leanok`, `\uses`, citations, and theorem hypotheses
   remain faithful;
5. both the complete build and the focused Fundamental-Theorem/SPT build compile
   repeatedly with no new unresolved references;
6. the blueprint web build and declaration synchronization introduce no new
   failures.

### Display hierarchy for formal declarations

The blueprint is a mathematical document, not an inventory containing one
numbered entry for every declaration. Apply the following hierarchy.

1. Display definitions that introduce mathematical objects and theorems that
   state source-level results or substantial new implications.
2. Display a reusable intermediate consequence as a lemma. Display an
   immediate named consequence of a theorem as a corollary when that relation
   is mathematically informative.
3. Do not give separate numbered entries to structure-field projections,
   accessor statements, immediate unfoldings of a predicate, or the two
   components of a conjunction already stated in a parent entry. Keep these
   declarations in Lean, but attach their `\lean{...}` tags to the parent
   definition, theorem, or lemma whose content contains them.
4. When theorem data and an existential witness expose the same equations,
   state the equations once at the natural mathematical level. Group the
   transport declarations under that entry instead of repeating the same
   statement for each representation of the data.
5. Keep a separately numbered final formula only when later mathematics
   cites the formula itself. Such a direct consequence should normally be a
   lemma or corollary, not a theorem.
6. A worked-example entry tags the data and the statements that carry
   example-specific content: the example's compression datum, its remainder
   theorem, and its numeric slot and dimension counts. It does not tag a
   per-example restatement of a generic field lemma, and the example module
   does not state one. The clauses that hold of every example are carried by
   the `\uses` edge to the general theorem whose field lemmas prove them, so a
   new example adds no declaration that only projects a field of its own datum.

Before removing an entry, search all `\uses` and `\ref` occurrences of its
label. Redirect genuine dependencies to the retained parent result, and keep
all declaration links on that result so that formalization coverage remains
visible.

The pictures are formulas in the language of [tenkz](https://github.com/LionSR/tenkz) 2
(`.deps/tenkz/v2/README.md` after `python3 scripts/tenkz/fetch_tenkz.py`), written
beside the mathematics they depict; there is no central figure catalogue. Print and
web set the same formulas (`.deps/tenkz/v2/blueprint/README.md`).

### Draw it instead of describing it

The blueprint is read by people. Where a tensor network or a circuit can be drawn, the picture is the statement, and
nothing repeats it. The rules are those of Edward Tufte.

1. **The picture replaces the formula.** A sum over indices, a product of traces or a list of gates that a picture shows is
   deleted, and its label moves to the picture. `\label{eq:...}` within a `tnmath` is an equation of the text like any other.
   Only `ch02_mps.tex` keeps both, where the pictures are explained.
2. **Names stand in the picture**, at the tensor, leg, wire or region that has them. No sentence tells what is red.
3. **A picture as small as a word stands in the sentence**: "the tensor `\tninline{\tn{ A }}` is normal". So do a row, a gate,
   a product. Where a letter says as much, the letter stays.
4. **What is compared stands side by side**, drawn alike, and colour marks only what changes. A proof is a chain of such
   pictures with its reason over the equality sign.
5. **Every sentence earns its place.** Left are the hypotheses, the choices, the estimates, the theorem that a step cites,
   and one line that says why the result is true. What goes: the formula in words, the plan of a proof that the proof then
   repeats, "note that", "in other words", "is a conclusion rather than an assumption", three adjectives where a number would do.
6. **No picture is decoration.** Each says exactly one formula or one geometry.

The statement keeps every hypothesis, `\label`, `\lean`, `\leanok`, `\uses`, source citation and paper-gap note.

Before:

```tex
The \emph{transfer map} of $A$ is the linear map $\E_A:\MN{D}\to\MN{D}$ defined by
\begin{align} \E_A(X) = \sum_{i=0}^{d-1} A^i X (A^i)^\dagger. \label{eq:mps_transfer_map} \end{align}
In pictures, the two copies of $A$ are joined by their physical legs, and $X$ closes the bonds on the right:
\begin{tnmath} \[ \E_A(X) = \tn{ A & X) \\ \bar A & } \] \end{tnmath}
```

After:

```tex
The \emph{transfer map} of $A$ is the linear map on $\MN{D}$
\begin{tnmath}
    \begin{equation} \E_A(X) = \tn{ A & X) \\ \bar A & } \label{eq:mps_transfer_map} \end{equation}
\end{tnmath}
```

The first section of the chapter on the Fundamental Theorem for arbitrary tensors (`chapter/ch25_asymmetric_ft_pictures.tex`)
is the model of a proof in pictures.

Pictures are symbols in formulas, in the language of tenkz 2:

```tex
\begin{tntensors}                       % the tensors of the formulas that follow; equations are counted anew
    \tndeclare{B}{mps, gray}
    \tndeclare{V}{matrix, taper-right, blue, right[blue,heavy]}
\end{tntensors}
\begin{tnmath}                          % displays and proofs
    \begin{tnproof}
        \tn{ B & V } \by{\eqref{one}} \tn{ V & W & B & V } + \tn{ V' & W' & B & V } \by{\eqref{block}} \tn{ V & C }
    \end{tnproof}
\end{tnmath}
```

A `tnmath` stands on its own line and holds displays; `\tninline{ \tn{ A } }` is a formula within a sentence. A label `eq:...`
in either is an equation of the blueprint, with its number, and both the text and the pictures cite it. Any other label is a
letter, (a), for the steps of a proof, known up to the next `tntensors`. Print and web set the same source with LuaLaTeX,
and the web build fails if a step does not follow from the equations it cites. Check a chapter before committing it:

```bash
texlua .deps/tenkz/v2/tex/tn.lua check --strict blueprint/src/chapter/ch25_asymmetric_ft_pictures.tex
```

The words used most, in the order of a chapter on matrix product states:

| Formula | Picture |
|---|---|
| $A^i$, $A^w$ for a word $w$ | `\tn{ A }`, `\tn{ A : up[heavy]=w }` |
| $\sum_\sigma\tr(A^{\sigma_1}\cdots A^{\sigma_N})\ket\sigma$ | `\tn[trace]{ A & A & \cdots & A }` |
| $\sum_i A^i X (A^i)^\dagger$, $\sum_i (A^i)^\dagger X A^i$ | `\tn{ A & X) \\ \bar A & }`, `\tn{ (X & A \\ & \bar A }` |
| $\sum_i (A^i)^\dagger A^i=\Id$, $\sum_i A^i(A^i)^\dagger=\Id$ | `\tn{ ( & A \\ & \bar A } = \tn{ ( }`, `\tn{ A & ) \\ \bar A & } = \tn{ ) }` |
| $\E(\rho)=\rho$ | `\tn{ A & \rho) \\ \bar A & } = \tn{ \rho) \\ }` |
| $\tr(XY)$ | `\tn[trace]{ X & Y }` |
| $\tr_2\rho$ | `\tn[trace=y_2]{ \rho : gate, wide=2 & }` |
| an isometry $V:\C^{D_k}\to\C^D$, $V^\dagger V=\Id$ | `\tndeclare{V}{matrix, taper-right, right[blue]}`, `\tn{ V^\dagger & V } = \tn[bond[blue]]{ - }` |
| $B^i=XA^iX^{-1}$ | `\tn{ B } = \tn{ X & A & X^{-1} }` |
| $\sum_j u_{ij}A^j$ | `\tn{ u \\ A }` with `\tndeclare{u}{gate, yellow}` |
| a vector at the end of a chain | `\tn{ A & \|\varphi\rangle }` |

* A `tntensors` begins anew: the declarations of an earlier one are not known in the formulas after it.
* A name declared by `\tndeclare` keeps its look under indices, `\bar`, `\tilde` and `^\dagger`: declare `P`, not `P_k`.
* Where nobody cites a formula, use `\[ \]`, `gather*` and `align*`, which have no number.
* A formula wider than the text is an error: leave out a tensor of a long row, or take two lines.
* A proof that is a computation is a chain of pictures. A proof that chooses, counts or estimates stays in words.

Two scripts of tenkz help:

```bash
# labels, formulas within formulas, and pictures outside of a tnmath
python3 .deps/tenkz/v2/blueprint/check_pictures.py blueprint/src/content.tex blueprint/src/chapter
# a chapter as in print: /tmp/out/chapter.pdf
.deps/tenkz/v2/blueprint/typeset_chapter.sh /tmp/out ch03_single
```

One tensor has one look within a section: the same colour for a block and for the bonds that belong to it. Use the
standard terms: *irreducible block*, *invariant subspace*, *gauge transformation*. Do not call blocks "pieces", and do
not call the passage to an invariant subspace "cutting".

### Other diagrams

Quantum circuit diagrams are drawn with quantikz (the TikZ library
`quantikz2`, loaded in `blueprint/src/macros/diagrams.tex`): write a
`quantikz` environment in a `center` environment beside the construction,
with a comment naming the construction, its source passage and the
ink-to-symbol map. The web bridge captures it like a tenkz picture.

Every diagram source must include adjacent comments stating the represented
formula or source passage, the ink-to-index correspondence, the contracted and
open legs, and the resulting boundary signature. Prefer exact mathematics to
a decorative picture when the source does not specify an unambiguous network.

PEPS blueprint statements should keep the relevant tensor-network diagram
attached to the theorem, lemma, or definition whose content it depicts. If the
source paper proves a step by a diagrammatic equality or a blocked-region
picture, the blueprint entry should contain the corresponding native diagram and
the proof sketch should name the regions or inserted tensors appearing in it.

## Lean Blueprint Macros
- `\lean{Namespace.DeclName}` — links to Lean declaration
- `\leanok` — marks definition/theorem/proof as fully formalized
- `\uses{label1, label2}` — declares dependency edges for the graph
- `\notready` — marks as not ready for formalization (orange in graph)
- `\mathlibok` — already in Mathlib (dark green in graph)

## Dependency Graph Colors (web)
- **Light green box**: definition with `\lean` + `\leanok` (defined in Lean)
- **Green**: theorem stated + `\lean` + `\leanok` (stated in Lean)
- **Dark green**: theorem with proof also `\leanok` (fully proved)
- **Blue**: ready to state/prove (all deps are done)
- **Orange**: `\notready` (needs more blueprint work)

## Bibliography Workflow
1. Run `python3 scripts/tenkz/fetch_tenkz.py` from the repository root.
2. Edit `blueprint/src/references.bib` (standalone, AuthorYYYYKeyword keys)
3. Run `cd blueprint/src && latexmk -lualatex -interaction=nonstopmode print.tex` (generates `print.bbl`)
4. Copy `blueprint/src/print.bbl` → `blueprint/src/web.bbl`  ← **must do this every time bib changes**
5. Run `leanblueprint web` (plasTeX reads `web.bbl`)
6. Citation key format: e.g., `Cirac2021Matrix`, `PerezGarcia2007Matrix`

## Stale/Corrupt Aux File Recovery
If LaTeX reports `! File ended while scanning use of \@newl@bel` on startup:
- The `.aux` file was truncated by a previous killed/timed-out run
- Fix: `rm -f blueprint/src/print.aux blueprint/print/print.aux blueprint/print.aux`
- Then rerun latexmk — it rebuilds the aux from scratch cleanly
- After rebuild, copy fresh `print.bbl` → `web.bbl`

## Build Commands

The complete blueprint uses `blueprint/src/content.tex` as its chapter router.
The Fundamental Theorem of Matrix Product States volume uses the restricted
router `blueprint/src/content_ft_mps.tex` and is built by the repository script
shown below.

```bash
python3 scripts/tenkz/fetch_tenkz.py
cd blueprint
leanblueprint pdf     # PDF → blueprint/print/print.pdf
leanblueprint web     # HTML → blueprint/web/
leanblueprint serve   # local server at http://0.0.0.0:8000/
leanblueprint all     # pdf + web + checkdecls
cd ..
python3 -m pip install 'pagefind[extended]==1.5.2'
python3 scripts/add_blueprint_search.py --web-root blueprint/web  # search index → blueprint/web/pagefind/
./scripts/blueprint/build_blueprint_ch01_12.sh  # FT--MPS PDF → blueprint/print/print12.pdf
```

## Fact-Check Lessons
- **Chapter 2**: `mpv` in Lean returns a scalar (the σ-component), NOT a ket vector. The ket is `mpvState`. Blueprint presents the ket form (standard physics) but `\lean{MPTensor.mpv}` points to the component function — this is acceptable as long as it's clear.
- **Chapter 2**: Overlap and inner product differ by conjugation. Lean: `mpvOverlap A B N = star (mpvInner A B N)`. The overlap sums $V_\sigma \overline{W_\sigma}$; the inner product sums $\overline{V_\sigma} W_\sigma$.

## Citing external sources (verified conventions)

External theorem/equation numbers were cross-checked against the **PDF-converted text** (never the LaTeX source, which can be inaccurate). Paper sources are the arXiv PDFs.

- **Wolf** (`Wolf2012Quantum`): sub-parts use a **parenthetical** form with no word — `Theorem~6.2(1)`, `Corollary~7.2(3)`, `Theorem~2.1(4)`, `Lemma~6.3(b)` — matching Wolf's bare `1. 2. 3.` enumeration. Spell out environment words (`Lemma~`, `Equations~`; never `Lem.`/`Eqs.`). Implications: `Proposition~7.6, (1)$\Rightarrow$(3)` / `$\Leftrightarrow$`.
- **MPDO paper** is cited on the **arXiv preprint** key `Cirac2016MPDO_arXiv` with **Arabic** numbers (Theorem 2.10 = proportional FT, Corollary 2.11 = equal FT, Theorem 4.14(ii) = MPDO structure, Section 2.3 = canonical forms). The published-Annals key `Cirac2017MPDO_AnnPhys` (Roman II.1/IV.13) is **not** used in citations — its numbering is not locally verifiable.
- **CPGSV21** (`Cirac2021Matrix`, RMP) uses **Roman** numbering exclusively (Theorem IV.4 = proportional FT, Corollary IV.5 = equal FT, Theorem IV.16 = ground-space generation, Definition IV.2 = basis of normal tensors, Section II.B.3 = correlations). It has a single appendix (A); do not cite an "Appendix B" to it.
- **PGVWC07** (`PerezGarcia2007Matrix`): Theorem 4 = TI canonical form, Theorem 5 = periodic decomposition, Lemma 3 = matrix-span lemma. Cite resolved numbers, never internal `\label`s (`Th:TIcanonical`, etc.).
