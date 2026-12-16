# Audit: Wave T-12a3 — Collapse Low-Dim and `dim ≤ 3` Refinement Stacks onto General SSOTs

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/FundamentalTheorem/Refinement/`

## Summary

Wave T-12a3 collapses the redundant `dim ≤ 3`, `D = 3`, and `physDim ≤ 3` root-rank lifting stacks
in `TNLean/MPS/FundamentalTheorem/Refinement/` onto the general SSOTs (`QuquartRootRank.lean`,
`QuarticRootRank.lean`, `RectRankTwoCompression.lean`, and `LowDimWordExpansion.lean`) while
deleting `FaithfulBlockRootRank.lean` and preserving 100% of mathematical coverage (generalizing
`QuarticRootRank.lean`'s `D = 4` theorems to `D ≤ 4` so every retired `D = 3` and reducible `D = 4`
theorem is strictly subsumed):

1. **Part 1 (`LowRankRootRank` & `QuquartRootRank` & `QuinticRankThreeRootRank`):**
   - Retired all 8 `*_le_three` target-Choi-rank and `physDim ≤ 3` Theorem 4.1 declarations from
     `LowRankRootRank.lean`, which are strictly subsumed by the `*_le_four` declarations in
     `QuquartRootRank.lean` (`≤ 3` implies `≤ 4`).
   - Factored the shared helpers `Channel.isIrreducible_wordSpan_one` and
     `Channel.choiRank_le_pow_of_hasWordExpansion` in `QuarticRootRank.lean` (deduplicating private
     copies in `QuquartRootRank.lean` and `QuinticRankThreeRootRank.lean`), and exported the shared
     block-power projection bound `Channel.finrank_block_wordSpan_pow_le` from
     `LowRankRootRank.lean` (replacing `QuquartRootRank.lean`'s private `conjVLMQuquart` /
     `block_wordSpan_pow_le_map_ququart`).
2. **Part 2 (`FaithfulBlockRootRank` & `MultiThreeBlockRootRank` & `QuarticRootRank`):**
   - Deleted `TNLean/MPS/FundamentalTheorem/Refinement/FaithfulBlockRootRank.lean` (−235 LOC),
     relocating its two live helpers (`Channel.fixedPoint_pow_of_fixedPoint` and
     `Channel.isIrreducibleFamily_of_single_isometry`) into `FaithfulBlockDecomp.lean`.
   - Retired the `≤ 3` multi-block subspace-product and channel-lifting stack from
     `MultiThreeBlockRootRank.lean` (−410 LOC), keeping its four live general declarations
     (`Submodule.finrank_map_add_finrank_inf_ker`,
     `Matrix.exists_isUnit_mem_sq_of_compressed_pred_one`,
     `Matrix.finrank_le_finrank_mul_add_mul_of_compressed_pred_one`, and
     `Channel.lower_eq_zero_of_proj_invariant`) and dropping its `QutritRootRank` import.
   - Generalized `QuarticRootRank.lean`'s single- and total-bond-dimension `D = 4`
     (`*_fin_four`/`*_eq_four`) declarations to `D ≤ 4` (`*_le_four`, `∑ dim ≤ 4`), strictly
     subsuming all retired `D = 3` and reducible `D = 4` declarations from `QutritRootRank.lean`
     and `FaithfulBlockRootRank.lean` while preserving all `blocks_le_four`,
     `blockDecomp_hasWordExpansion`, and `fin_five` signatures verbatim.
3. **Part 3 (`QutritRootRank` & `RectRankTwoCompression` & `LowDimWordExpansion`):**
   - Relocated `MPSTensor.isPDivisibleChannel_of_isPRefinable_of_isPeriodic` from
     `QutritRootRank.lean` to `DivisibleOfRefinable.lean` beside
     `isPDivisibleChannel_of_isPRefinable_toTensorFromBlocks`.
   - Made `LowDimWordExpansion.hasWordExpansion_of_irreducible_finrank_le_four` self-contained at
     `d ≤ 1` (removing its dependency on `hasWordExpansion_of_irreducible_le_three`), allowing
     `QutritRootRank.lean` to import `LowDimWordExpansion` cleanly without cycles.
   - Trimmed `QutritRootRank.lean` (−577 LOC): replaced private rank-`≤ 1` and `diag(1, 1, 0)`
     normalizations with `RectRankTwoCompression`'s `rank_le_one_dichotomy_rect` and
     `exists_units_mul_eq_diag11_rect`, retired duplicate skew-square / `(2, 1)`-compression /
     `fin_three` channel and MPS theorems onto `LowDimWordExpansion` and `QuarticRootRank`, and
     consolidated `Matrix.hasWordExpansion_of_irreducible_le_three` (from `QuarticWordExpansion`)
     and `Matrix.hasWordExpansion_of_irreducible_rank_le_two` (from `RectRankTwoCompression`) beside
     `Matrix.allSingular_classification_fin_three`.

## Deleted Lean Module & Retired / Generalized Public Declarations

1. **Deleted:** `TNLean/MPS/FundamentalTheorem/Refinement/FaithfulBlockRootRank.lean` (235 LOC):
   - Relocated to `FaithfulBlockDecomp.lean`: `Channel.fixedPoint_pow_of_fixedPoint`,
     `Channel.isIrreducibleFamily_of_single_isometry`.
   - Retired onto `QuarticRootRank.lean` (`*_le_four`):
     `Channel.choiRank_le_pow_of_faithful_fin_three`,
     `Channel.choiRank_le_pow_of_faithful_pow_fin_three`,
     `MPSTensor.isPRefinable_of_isPDivisibleChannel_of_faithful_fin_three`,
     `MPSTensor.isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_eq_three`,
     `MPSTensor.isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_isIrreducibleFormIIBlock_eq_three`,
     `Channel.choiRank_le_pow_of_faithful_not_irreducible_fin_four`,
     `Channel.choiRank_le_pow_of_faithful_pow_not_irreducible_fin_four`,
     `MPSTensor.isPRefinable_of_reducible_channel_root_of_faithful_fin_four`.
2. **Retired from `MultiThreeBlockRootRank.lean`** onto `QuarticRootRank.lean` (`*_le_four`):
   - `Matrix.finrank_le_finrank_mul_add_mul_of_irreducible_le_three`,
     `Matrix.finrank_le_finrank_mul_add_mul_pi`,
     `Matrix.finrank_le_pow_pi_of_irreducible_le_three`,
     `Channel.choiRank_le_pow_of_irreducible_blockDecomp_le_three`,
     `Channel.choiRank_le_pow_of_faithful_pow_blocks_le_three`,
     `MPSTensor.isPRefinable_of_isPDivisibleChannel_of_blocks_le_three`,
     `MPSTensor.isPRefinable_toTensorFromBlocks_of_blocks_le_three`.
3. **Retired from `QutritRootRank.lean`** onto `LowDimWordExpansion.lean` and `QuarticRootRank.lean`
   (`*_le_four`):
   - `Matrix.mul_self_eq_top_of_equiv_skew_fin_three` → `Matrix.mul_self_eq_top_of_equiv_skew`,
   - `Matrix.exists_isUnit_mem_sq_and_finrank_le_sq_of_irreducible_fin_three` →
     `Matrix.hasWordExpansion_of_irreducible_le_three`,
   - `Matrix.finrank_le_pow_of_irreducible_fin_three` →
     `Matrix.finrank_le_pow_of_irreducible_le_four`,
   - `Channel.choiRank_le_pow_of_irreducible_fin_three`,
     `Channel.choiRank_le_pow_of_irreducible_pow_fin_three`,
     `MPSTensor.isPRefinable_of_cp_root_of_irreducible_fin_three`,
     `MPSTensor.isPRefinable_of_isPDivisibleChannel_of_irreducible_fin_three`,
     `MPSTensor.isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_fin_three`,
     `MPSTensor.isPDivisibleChannel_iff_isPRefinable_of_isIrreducibleFormIIBlock_fin_three` →
     `*_le_four` in `QuarticRootRank.lean`.
   - Relocated to `DivisibleOfRefinable.lean`:
     `MPSTensor.isPDivisibleChannel_of_isPRefinable_of_isPeriodic`.
4. **Retired from `LowRankRootRank.lean`** onto `QuquartRootRank.lean` (`*_le_four`):
   - `Channel.choiRank_le_pow_of_faithful_pow_target_choiRank_le_three`,
     `Channel.choiRank_le_pow_of_faithful_target_choiRank_le_three`,
     `MPSTensor.isPRefinable_of_isPDivisibleChannel_of_faithful_of_choiRank_le_three`,
     `MPSTensor.isPRefinable_of_isPDivisibleChannel_of_faithful_of_physDim_le_three`,
     `MPSTensor.isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_of_physDim_le_three`,
     `MPSTensor.isPDivisibleChannel_iff_isPRefinable_of_isIrreducibleFormIIBlock_of_physDim_le_three`,
     `MPSTensor.isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_physDim_le_three`,
     `MPSTensor.isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_isIrreducibleFormIIBlock_of_physDim_le_three`.
5. **Generalized in `QuarticRootRank.lean`** (`D = 4` → `D ≤ 4`):
   - `Matrix.finrank_le_pow_of_irreducible_fin_four` → `..._le_four`,
   - `Channel.choiRank_le_pow_of_irreducible_fin_four` → `..._le_four`,
   - `Channel.choiRank_le_pow_of_irreducible_pow_fin_four` → `..._le_four`,
   - `Channel.choiRank_le_pow_of_faithful_pow_fin_four` → `..._le_four`,
   - `Channel.choiRank_le_pow_of_faithful_fin_four` → `..._le_four`,
   - `MPSTensor.isPRefinable_of_cp_root_of_irreducible_fin_four` → `..._le_four`,
   - `MPSTensor.isPRefinable_of_isPDivisibleChannel_of_irreducible_fin_four` → `..._le_four`,
   - `MPSTensor.isPRefinable_of_isPDivisibleChannel_of_faithful_fin_four` → `..._le_four`,
   - `MPSTensor.isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_fin_four` → `..._le_four`,
   - `MPSTensor.isPDivisibleChannel_iff_isPRefinable_of_isIrreducibleFormIIBlock_fin_four` →
     `..._le_four`,
   - `MPSTensor.isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_eq_four` →
     `..._le_four`,
   - `MPSTensor.isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_isIrreducibleFormIIBlock_eq_four`
     → `..._le_four`.

## Blueprint, Paper-Gap, Glossary, and Aggregator Updates

- Updated `blueprint/src/chapter/ch22_periodic_ft_refinement_divisibility.tex` to remove all 10
  retired blueprint nodes (`lem:periodic_qutrit_skew_square`,
  `lem:periodic_qutrit_irreducible_word_span`, `lem:periodic_qutrit_root_rank`,
  `lem:periodic_qutrit_refinement`, `lem:periodic_faithful_qutrit_and_quartic_root_rank`,
  `lem:periodic_unrestricted_multi_three_block_lifting`,
  `thm:periodic_multi_three_block_root_rank_refinement`, `thm:periodic_qutrit_thm_4_1_equivalence`,
  `thm:periodic_multiblock_qutrit_thm_4_1_equivalence`,
  `thm:periodic_qutrit_physdim_refinement_equivalence`), align surviving labels and `\uses` edges
  with the acyclic Lean import graph, and format with `scripts/latexindent`.
- Updated `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`, `docs/paper-gaps/README.md`, and
  `docs/glossary.md` to cite the unified `D ≤ 4` (`QuarticRootRank`) and `d ≤ 4`
  (`QuquartRootRank`) SSOTs and remove references to deleted `FaithfulBlockRootRank`.
- Regenerated `TNLean/MPS/FundamentalTheorem/Refinement.lean` via
  `scripts/generate_import_aggregators.py`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). Every
retired `dim ≤ 3` / `D = 3` / `physDim ≤ 3` specialization had zero remaining live callers outside
the retired modules themselves and is strictly subsumed by the unified `D ≤ 4` (`QuarticRootRank`)
and `d ≤ 4` (`QuquartRootRank`) SSOT declarations.
