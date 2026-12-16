# Audit: Wave T-12a2 — Retire `QuarticAllSingularRankTwo` and `QuarticCompressedStepTwo` onto General Refinement SSOTs

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/FundamentalTheorem/Refinement/`

## Summary

Wave T-12a2 retires the two `D = 4`-specialized copies in `TNLean/MPS/FundamentalTheorem/Refinement/`
that were strictly superseded by arbitrary-dimension general SSOT modules in the same directory:

1. **`QuarticAllSingularRankTwo.lean` → `RectRankTwoCompression.lean`:** Every result in
   `QuarticAllSingularRankTwo.lean` (`allSingular_fin_two_kernel_or_range`,
   `submatrix_three_det_eq_zero_of_rank_le_two`, and
   `allSingular_rank_le_two_compressed_three_one_fin_four`) is a `D = 4` specialization of the
   rectangular/arbitrary-dimension theorems in `RectRankTwoCompression.lean`
   (`rank_le_one_dichotomy_rect`, `submatrix_three_det_eq_zero_of_rank_le_two_rect`, and
   `allSingular_rank_le_two_compressed_pred_one`). All three downstream call sites
   (`QuarticAllSingular.lean`, `QuarticKoszulExpansion.lean`, `QuarticCompressedExpansion.lean`)
   now invoke `allSingular_rank_le_two_compressed_pred_one (le_refl 4)` directly, and
   `QuarticAllSingularSmallU.lean` imports `QuarticAllSingularLowRank` directly instead of going
   through the deleted module.
2. **`QuarticCompressedStepTwo.lean` → `CodimTwoCompressedStepTwo.lean` & `CodimTwoCompressedNormForm.lean`:**
   Every result in `QuarticCompressedStepTwo.lean` (`vLM`, `pLM`, `fLM`, `piL` with their `_apply`
   lemmas, `finrank_outer42_add_compl_le`, `finrank_le_mul_add_mul_of_sq_one_std`, and
   `finrank_le_mul_add_mul_of_compressed_two_one_std`) is the `m = 2` (`d = m + 2 = 4`)
   specialization of the coordinate linear maps (`c2vLM 2`, `c2pLM 2`, `c2fLM 2`, `c2piL 2`) in
   `CodimTwoCompressedNormForm.lean` and the general theorems (`finrank_outer_add_compl_le`,
   `finrank_le_mul_add_mul_of_codimTwoStd`) in `CodimTwoCompressedStepTwo.lean`. Both downstream
   callers (`QuarticCompressedNormForm.lean` and `QuarticCompressedExpansion.lean`) now invoke the
   general `m = 2` SSOTs directly while preserving 100% of their public theorem signatures and
   hypotheses.

## Deleted Lean Modules & Retired Public Declarations (2 files, −1,149 LOC)

1. `TNLean/MPS/FundamentalTheorem/Refinement/QuarticAllSingularRankTwo.lean` (629 LOC):
   - `Matrix.allSingular_fin_two_kernel_or_range` → superseded by `Matrix.rank_le_one_dichotomy_rect`
   - `Matrix.submatrix_three_det_eq_zero_of_rank_le_two` → superseded by
     `Matrix.submatrix_three_det_eq_zero_of_rank_le_two_rect`
   - `Matrix.allSingular_rank_le_two_compressed_three_one_fin_four` → superseded by
     `Matrix.allSingular_rank_le_two_compressed_pred_one` (`d = 4`)
2. `TNLean/MPS/FundamentalTheorem/Refinement/QuarticCompressedStepTwo.lean` (520 LOC):
   - `Matrix.vLM`, `Matrix.vLM_apply` → superseded by `Matrix.c2vLM 2`, `Matrix.c2vLM_apply`
   - `Matrix.pLM`, `Matrix.pLM_apply` → superseded by `Matrix.c2pLM 2`, `Matrix.c2pLM_apply`
   - `Matrix.fLM`, `Matrix.fLM_apply` → superseded by `Matrix.c2fLM 2`, `Matrix.c2fLM_apply`
   - `Matrix.piL`, `Matrix.piL_apply` → superseded by `Matrix.c2piL 2`, `Matrix.c2piL_apply`
   - `Matrix.finrank_outer42_add_compl_le` → superseded by `Matrix.finrank_outer_add_compl_le`
   - `Matrix.finrank_le_mul_add_mul_of_sq_one_std` → superseded by
     `Matrix.finrank_le_mul_add_mul_of_codimTwoStd` (`m = 2`)
   - `Matrix.finrank_le_mul_add_mul_of_compressed_two_one_std` → superseded by
     `Matrix.finrank_le_mul_add_mul_of_codimTwoStd` (`m = 2`)

## Blueprint, Paper-Gap, and Aggregator Updates

- Updated `blueprint/src/chapter/ch22_periodic_ft_refinement_divisibility.tex` to remove all 14
  retired `\lean{...}` declaration tags, separate the general word-expansion criteria
  (`lem:periodic_word_expansion_criteria`) and codimension-two normal-form / outer-product /
  step-two expansion layer (`lem:periodic_codim_two_step_two`) so the blueprint dependency graph
  matches the acyclic Lean import graph cleanly, and repoint the quartic classification and branch
  proofs onto `lem:periodic_rect_rank_two_compression` and `lem:periodic_codim_two_step_two`.
- Updated `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex` to replace the retired `\doclink`
  and `\leanid` citations with `RectRankTwoCompression`, `CodimTwoCompressedStepTwo`, and
  `Matrix.allSingular_rank_le_two_compressed_pred_one`.
- Regenerated `TNLean/MPS/FundamentalTheorem/Refinement.lean` via
  `scripts/generate_import_aggregators.py`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). All live
callers were migrated directly onto the general `RectRankTwoCompression` and
`CodimTwoCompressedStepTwo` SSOT declarations in the same change.
