# Audit: Wave T-12a1 — Retire `PairWordSpan` Detour and Dead `TraceSeparation` Tail

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/CanonicalForm/PairWordSpan/`,
`TNLean/MPS/CanonicalForm/BlockSeparation/TraceSeparation.lean`

## Summary

Wave T-12a1 (PR 1 of Wave T-12a) retires the abandoned Burnside–Jacobson subdirect-product-algebra
homogenization detour in `TNLean/MPS/CanonicalForm/PairWordSpan/` together with its dead
cumulative and all-word pair-separation tail in `BlockSeparation/TraceSeparation.lean`, eliminating
~1,650 net lines of dead Lean code while leaving the live homogeneous block-separation pipeline
intact.

Earlier development attempted to derive fixed-length homogeneous `PairTraceSeparatingAt` via a
three-step detour: (1) show all-length `PairTraceSeparatingAll` using the subdirect product algebra
`pairAlgSpan` and Skolem–Noether (`PairWordSpan/{Algebra,BurnsideJacobson}.lean`),
(2) extract a finite cumulative cutoff `PairTraceSeparatingUpTo` by Noetherian stabilization
(`TraceSeparation.lean`), and (3) homogenize back to a fixed length using period-window identity
padding (`PairWordSpan/Span.lean`). That route was completely superseded by the direct three-block
trace-reduction and ground-space intersection path in `BlockSeparation/{DirectSumGroundSpace,
DirectSumInput,DirectSumSelectors,PostBlockedRepresentativeSpan,Selectors}.lean`, which produces
homogeneous `PairTraceSeparatingAt` directly without cumulative spans, subdirect-product algebra,
or period-window identity padding.

Zero external Lean callers existed outside `PairWordSpan/`, `TraceSeparation.lean`, and the
generated `CanonicalForm.lean` aggregator.

## Deleted Lean Modules (4 files, 1,343 LOC)

1. `TNLean/MPS/CanonicalForm/PairWordSpan.lean` (13L) — generated aggregator for `PairWordSpan/`.
2. `TNLean/MPS/CanonicalForm/PairWordSpan/Algebra.lean` (592L) — retired `MatD`, `pairAlgSpan`,
   subdirect-product projection fullness, Skolem–Noether graph-case detection, and two-sided axis
   ideal dichotomy (`subdirect_matrix_pair_eq_top_or_eq_graph_algEquiv`,
   `subdirect_matrix_pair_eq_top_of_dim_ne`, and supporting lemmas).
3. `TNLean/MPS/CanonicalForm/PairWordSpan/Span.lean` (428L) — retired homogeneous pair-identity
   padding (`pairIdentity_mem_pairWordTupleSpan_*`) and cumulative-to-homogeneous conversion lemmas
   (`pairWordTupleSpanTop_of_pairCumulativeWordTupleSpanTop_of_identity_padding`,
   `pairTraceSeparatingAt_of_pairTraceSeparatingUpTo_of_identity_padding`, and finite-family
   variants).
4. `TNLean/MPS/CanonicalForm/PairWordSpan/BurnsideJacobson.lean` (310L) — retired the
   Burnside–Jacobson all-length and period-window pair-separation theorems
   (`pairAlgSpan_eq_top_of_injective_*`, `pairTraceSeparatingAll_of_injective_*`,
   `exists_pairTraceSeparatingAt_of_*_period_window`, and finite-family wrappers).

## Trimmed Module

- `TNLean/MPS/CanonicalForm/BlockSeparation/TraceSeparation.lean` (−306L):
  - Retired the unused cumulative and all-word pair-separation definitions and theorems
    (`pairEvalWordTuple`, `pairCumulativeSpan`, `PairCumulativeWordTupleSpanTop`,
    `PairTraceSeparatingUpTo`, `PairTraceSeparatingAll`, `pairAllWordsSpan`, `PairAllWordsSpanTop`,
    `pairEvalWordTuple_mem_pairCumulativeSpan`, `pairCumulativeSpan_mono`,
    `PairTraceSeparatingUpTo.mono`, `pairTraceSeparatingUpTo_of_pairTraceSeparatingAt`,
    `pairCumulativeWordTupleSpanTop_*`, `pairTraceSeparatingUpTo_of_*`,
    `pairAllWordsSpanTop_*`, `pairTraceSeparatingAll_of_pairAllWordsSpanTop`,
    `exists_pairCumulativeWordTupleSpanTop_of_pairAllWordsSpanTop`,
    `exists_pairTraceSeparatingUpTo_*`, and
    `exists_forall_pairTraceSeparatingUpTo_of_forall_pairTraceSeparatingAll`).
  - Dropped the now-unused `Mathlib.RingTheory.Noetherian.Defs` import and item 5 from the module
    docstring.
  - Preserved all live fixed-length homogeneous pair-separation and block-selector declarations
    (`WordTupleSpanTop.isInjective_one`, `BlockEntryIndex`, `blockEntryValue`,
    `WordTupleSpanTop.exists_one_letter_simultaneous_left_inverse`, `IsMPOBlockLeftInverse`,
    `WordTupleSpanTop.exists_mpo_block_left_inverse`, `wordEntryFamily`,
    `HasFiniteWordTraceSeparation`, `hasFiniteWordTraceSeparation_of_wordTupleSpanTop`,
    `HasBlockSelectorWords`, `HasBlockSelectorOn`, `HasPairBlockSeparatingWords`, `pairWordTuple`,
    `PairWordTupleSpanTop`, `PairTraceSeparatingAt`, `pairTraceSeparatingAt_symm`,
    `pairTraceSeparatingAt_uncast_left`,
    `exists_wordTupleSpanTop_of_hasFiniteWordTraceSeparation`,
    `hasFiniteWordTraceSeparation_iff_exists_wordTupleSpanTop`,
    `pairWordTupleSpanTop_of_pairTraceSeparatingAt`,
    `pairTraceSeparatingAt_of_pairWordTupleSpanTop`,
    `pairWordTupleSpanTop_iff_pairTraceSeparatingAt`, and `pairTraceSeparatingAt_block`).

## Blueprint & Aggregator Updates

- `blueprint/src/chapter/ch13_parent_hamiltonian_block_intersections.tex`:
  - Removed the three dead detour lemmas (zero downstream `\uses` or `\ref`):
    `lem:all_length_pair_trace_separation_finite_cutoff`, `lem:pair_algebra_projection_fullness`,
    and `lem:pair_trace_separation_homogenization_with_padding`.
  - Moved the two surviving fixed-length duality tags
    (`MPSTensor.pairTraceSeparatingAt_of_pairWordTupleSpanTop` and
    `MPSTensor.pairWordTupleSpanTop_iff_pairTraceSeparatingAt`) onto
    `lem:pair_trace_separation_to_pairwise_block_separation`.
  - Pruned the eight retired `\lean{...}` tags (`pairAlgSpan` plus the seven cumulative/all-word
    predicates and spans) and corresponding prose from `def:pair_trace_separation_words`.
- Regenerated `TNLean/MPS/CanonicalForm.lean` via `scripts/generate_import_aggregators.py` to remove
  `import TNLean.MPS.CanonicalForm.PairWordSpan`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). None of
the retired declarations had live callers outside the deleted files, `TraceSeparation.lean`, and
the generated `CanonicalForm.lean` aggregator.
