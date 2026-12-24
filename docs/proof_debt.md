# Proof debt

Proof debt is anything that makes the next theorem more expensive than it should be. It is
tracked as issues with the label `proof-debt`, sub-issues of
[#4529](https://github.com/LionSR/TNLean/issues/4529). The `find-simplification` skill, with
its TNLean addendum in `.claude/skills/find-simplification/SKILL.md`, is the way to look for
it; [`tactic_development.md`](tactic_development.md) says what to do with repeated tactic text.

| Category | Meaning |
|----------|---------|
| `duplication` | The same lemma, definition or structure stated or proved in several files |
| `architecture` | Directory and layering problems; filename-prefix pseudo-modules; orphan files |
| `abstraction-gap` | A missing general interface that forces a development per case |
| `proof-length` | Overlong proofs caused by missing lemmas or simp API |
| `api-design` | Core definitions without simp or ext lemmas; parallel variants of one predicate |
| `generality` | Special-case theorems where one general statement would serve |
| `hygiene` | Non-terminal `simp`, debug artifacts, `set_option` debris, stale TODOs |
| `naming-docs` | Systematic naming inconsistency; missing module docstrings |
| `dead-weight` | Unimported files, unused declarations, superseded developments |

## Rules

- **Evidence first.** An issue names the files and gives counts that were checked.
- **Rank by compounding cost.** Breadth and recurrence outrank size: an annoyance touched
  every week outranks a long file nobody edits.
- **Deletion outranks abstraction.** When a duplication can be resolved by abstracting it or
  by deleting one side, delete: the general route stays, the superseded one goes, and the
  blueprint cites the survivor. Git history keeps everything; `Archive/` is for results of
  historical value.
- **Degenerate regimes are not generality.** Bond dimension 0, empty chains and
  zero-dimensional physical spaces are excluded by the cited papers, so carrying them is less
  faithful, not more general.
- **One debt per pull request.** Its title is `refactor(scope): …` and its body gives the net
  line change, which should be negative; a positive one says which later deletion it enables.
  Theorem statements change only when the debt is the statement, under the faithfulness rule
  of `CLAUDE.md`.
- **Finished means gone.** A debt is closed when the duplication is out of the tree, not when
  a replacement stands beside it.

## Standing notes

- **D11 (plumbing tax)** — `finCongr`/`Fin.cast` transport sites and
  inference-redundant `(d := d) (D := D)` annotations (`matrix_entry_cases`
  was rejected in #4627 and retired from the open candidate list). Fix
  remaining plumbing as transport lemma packs, simp sets, and tactic
  promotion — not a Fin-generalization rewrite.
- **D12 (scope-restriction accumulation)** — Count of 2026-12-24: 708
  `**Scope restriction**` markers in 639 files and 506 `**Local fix**`
  markers in 436 files, 951 files in all; the largest areas are
  `MPS/AreaLaw` 257, `MPS/Examples` 109, `MPS/Symmetry` 95, `PEPS/Injectivity` 94, `MPS/MPU` 90, `MPS/MPDO` 89. Consolidate redundant
  per-declaration markers to one per module or definition, and remove the
  mathematical restrictions that remain.
- **Kept although unused** — counterexamples and the named endpoints of a
  development are not dead weight: among them `WeightedCounterexamples.lean`,
  the generalized valence-bond-state results, `actualFillScanRound_*` and
  `thm_4_1_p_refinement_forward_witness`.
