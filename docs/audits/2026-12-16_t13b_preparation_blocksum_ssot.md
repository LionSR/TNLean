# Audit: Wave T-13b — Retire Orthogonal-Block & Unit-Weight Multiplicity-1 Stepping Stones onto `RepeatedOverlapping` SSOT

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/Preparation/BlockSum/`, `TNLean/MPS/Preparation/Measurement/`

## Summary

Wave T-13b retires the superseded orthogonal-block, multiplicity-one, and unit-weight
stepping-stone error and measurement-preparation stack (`BlockSumError.lean`,
`NonNormalMeasurementPreparation.lean`, `SecondOrderBlockOverlap.lean`, and
`SecondOrderBlockError.lean`; 2,236 LOC total) onto the general arbitrary-multiplicity,
arbitrary-nonzero-complex-weight, overlapping-blocks SSOT in:

- `TNLean/MPS/Preparation/BlockSum/RepeatedOverlappingBlockWeights.lean` (first-order error),
- `TNLean/MPS/Preparation/BlockSum/RepeatedSecondOrderBlockError.lean` (second-order error for
  all `M ≥ 1`),
- `TNLean/MPS/Preparation/BlockSum/OneCopyPairState.lean` (one-copy placement with corrected
  coefficients `β'ⱼ = βⱼ (cⱼ / μ_{j,k_j}^q)^M`), and
- `TNLean/MPS/Preparation/Measurement/OverlappingMeasurementPreparation.lean` (and
  `ArbitraryOriginalSitePreparation.lean` for arbitrary tensors on original rings).

## Deleted Lean Modules (4 files, 2,236 LOC)

1. `TNLean/MPS/Preparation/BlockSum/BlockSumError.lean` (714 LOC)
2. `TNLean/MPS/Preparation/Measurement/NonNormalMeasurementPreparation.lean` (605 LOC)
3. `TNLean/MPS/Preparation/BlockSum/SecondOrderBlockOverlap.lean` (395 LOC)
4. `TNLean/MPS/Preparation/BlockSum/SecondOrderBlockError.lean` (522 LOC)

## Relocated Non-Duplicate Helper (1 moved cleanly, same name)

- `MPSTensor.one_sub_div_le_two_mul_of_sq_sub_sq_le` (18-line elementary real inequality
  `1 - s/t ≤ 2(t² - s²)` for `t² ≥ 1/2`): inlined directly into its sole caller
  `TNLean/MPS/Preparation/BlockSum/RepeatedSecondOrderBlockError.lean` (920 LOC total, well
  below the 1,000-line ceiling).

## Retired Declarations & General `RepeatedOverlapping` Replacements (no `@[deprecated]` aliases)

Per TNLean's no-alias policy (`AGENTS.md`, `docs/project_conventions.md`), all superseded
stepping-stone declarations were retired without deprecated aliases in favor of their general
replacements:

### From `BlockSumError.lean` (19 public, 4 private)
- **Orthogonal-block nilpotency helper:**
  `MPSTensor.eq_zero_of_hasEigenvalue_mixedMapLM_of_conjTranspose_mul_eq_zero` (together with
  private helpers `norm_le_of_hasEigenvalue_mixedMapLM_of_orthogonal`, `one_sub_le_of_eq_zero`):
  orthogonal `q₀`-site states make `Kraus.mixedMapLM` nilpotent (`OrthogonalBlockSum.lean`:
  `MPSTensor.mixedMapLM_eq_zero_of_conjTranspose_physicalMatrix_mul_eq_zero`), so orthogonal
  blocks are a direct special case of the overlapping-blocks theorems.
- **Orthogonal repeated-block error bounds:**
  `MPSTensor.exists_approximationError_le_repeatedBlockSum`,
  `MPSTensor.exists_approximationError_le_mul_repeatedBlockSum` →
  `MPSTensor.exists_approximationError_le_repeatedOverlappingBlockSum`,
  `MPSTensor.exists_approximationError_le_mul_repeatedOverlappingBlockSum`
  (`RepeatedOverlappingBlockWeights.lean`), and their second-order counterparts in
  `RepeatedSecondOrderBlockError.lean`.
- **Orthogonal one-copy error bounds:**
  `MPSTensor.exists_approximationError_le_repeatedBlockSum_oneCopy`,
  `MPSTensor.exists_approximationError_le_mul_repeatedBlockSum_oneCopy` →
  `MPSTensor.exists_approximationError_le_repeatedOverlappingBlockSum_oneCopy`,
  `MPSTensor.exists_approximationError_le_mul_repeatedOverlappingBlockSum_oneCopy`
  (`OneCopyPairState.lean`).
- **Multiplicity-1 complex/real/unit-weight & orthogonal-block error bounds and bridges:**
  `MPSTensor.CopyWeights.single`, `MPSTensor.repeatedBlockSum_single`, `single_disjoint` (private),
  `MPSTensor.nonNormalApproxOverlap_blockSum_eq_copyApproxOverlap`,
  `MPSTensor.blockSum_comp_of_eq_zero`, `MPSTensor.nonNormalApproxOverlap_comp_of_eq_zero`,
  `MPSTensor.ghzAmplitude_comp_of_eq_zero`, `exists_approximationError_le_blockSum_of_ne_zero`
  (private), `MPSTensor.exists_approximationError_le_overlappingBlockSum_complexWeight`,
  `MPSTensor.exists_approximationError_le_mul_overlappingBlockSum_complexWeight`,
  `MPSTensor.exists_approximationError_le_overlappingBlockSum_weight`,
  `MPSTensor.exists_approximationError_le_mul_overlappingBlockSum_weight`,
  `MPSTensor.exists_approximationError_le_overlappingBlockSum`,
  `MPSTensor.exists_approximationError_le_mul_overlappingBlockSum`,
  `MPSTensor.exists_approximationError_le_blockSum`,
  `MPSTensor.exists_approximationError_le_mul_blockSum` →
  `MPSTensor.exists_approximationError_le_repeatedOverlappingBlockSum`,
  `MPSTensor.exists_approximationError_le_mul_repeatedOverlappingBlockSum`
  (`RepeatedOverlappingBlockWeights.lean`), and
  `MPSTensor.exists_approximationError_le_repeatedOverlappingBlockSum_oneCopy`,
  `MPSTensor.exists_approximationError_le_mul_repeatedOverlappingBlockSum_oneCopy`
  (`OneCopyPairState.lean`, where `oneCopyWeight_of_subsingleton` evaluates `β'ⱼ = |μⱼ|^N` for
  multiplicity one).

### From `NonNormalMeasurementPreparation.lean` (6 public)
- **Orthogonal-block & divisible-length measurement preparation:**
  `MPSPreparation.exists_isOneRoundConversion_sum_blockIsometryState_of_encoding`,
  `MPSPreparation.exists_isOneRoundConversion_sum_blockIsometryState`,
  `MPSPreparation.copyApproxVector_eq_sum`,
  `MPSPreparation.sum_norm_sq_copyApproxVector`,
  `MPSPreparation.exists_isOneRoundConversion_copyApproxVector`,
  `MPSPreparation.exists_isOneRoundConversion_le_log_repeatedBlockSum` →
  `MPSPreparation.exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn`,
  `MPSPreparation.exists_isOneRoundConversion_le_log_of_mpvState_ne_zero`,
  `MPSPreparation.exists_isOneRoundConversion_le_log`
  (`OverlappingMeasurementPreparation.lean`), and
  `MPSPreparation.exists_isOneRoundConversion_le_log_arbitrary`
  (`ArbitraryOriginalSitePreparation.lean`).

### From `SecondOrderBlockOverlap.lean` (9 public)
- **Unit-weight multiplicity-1 second-order overlap helpers and bound:**
  `MPSTensor.embeddedBlockState_mul_coordEmbedding_mul_conjTranspose`,
  `MPSTensor.blockSum_mul_coordEmbedding`,
  `MPSTensor.transferMap_blockSum_embeddedBlockState`,
  `MPSTensor.transferMatrix_mul_mul_of_eq_trace_smul`,
  `MPSTensor.trace_mul_mixedMapLM_fixedPointTensor`,
  `MPSTensor.isIdempotentElem_mixedTransferMatrixLeft_blockSumPosLimit`,
  `MPSTensor.mixedTransferMatrixLeft_blockSumPosLimit_mul_mul`,
  `MPSTensor.norm_eq_of_forall_abs_norm_sub_le_pow`,
  `MPSTensor.exists_norm_mpvOverlap_polarPosTensor_blockSum_sub_one_le_sq` →
  `MPSTensor.exists_norm_relative_row_overlap_sub_ite_le_sq`
  (`RelativePolarCompression.lean`) and
  `MPSTensor.exists_norm_relative_row_overlap_sub_ite_le_exp_sq`
  (`RepeatedSecondOrderBlockError.lean`).

### From `SecondOrderBlockError.lean` (5 retired public; 1 relocated)
- **Unit-weight multiplicity-1 second-order error bounds:**
  `MPSTensor.one_sub_norm_nonNormalApproxOverlap_blockSum_le`,
  `MPSTensor.mpvOverlap_fixedPointTensor_embeddedBlockState`,
  `MPSTensor.exists_norm_mpvState_sq_sub_norm_sum_mpvOverlap_sq_le`,
  `MPSTensor.exists_approximationError_le_overlappingBlockSum_sq`,
  `MPSTensor.exists_approximationError_le_mul_overlappingBlockSum_sq` →
  `MPSTensor.norm_mpvState_sq_sub_norm_sum_mpvOverlap_sq_div_le`,
  `MPSTensor.exists_approximationError_le_repeatedOverlappingBlockSum_sq_one`,
  `MPSTensor.exists_approximationError_le_repeatedOverlappingBlockSum_sq`,
  `MPSTensor.exists_approximationError_le_mul_repeatedOverlappingBlockSum_sq`
  (`RepeatedSecondOrderBlockError.lean`).

## Caller, Aggregator, Blueprint, Paper-Gap & Glossary Updates

- `TNLean/MPS/Preparation/BlockSum/RepeatedSecondOrderBlockError.lean`: dropped
  `import TNLean.MPS.Preparation.BlockSum.SecondOrderBlockError` and inlined
  `MPSTensor.one_sub_div_le_two_mul_of_sq_sub_sq_le`.
- `TNLean/MPS/Preparation/Measurement/OverlappingMeasurementPreparation.lean`: dropped unused
  `import TNLean.MPS.Preparation.Measurement.NonNormalMeasurementPreparation` and updated the
  docstring of `exists_isOneRoundConversion_le_log`.
- `TNLean/MPS/Preparation/BlockSum/{RepeatedBlockSum,OverlappingBlockError,OneCopyPairState}.lean`:
  updated stale docstring mentions of `BlockSumError` and
  `exists_approximationError_le_overlappingBlockSum_complexWeight`.
- Regenerated `TNLean/MPS/Preparation/BlockSum.lean` and
  `TNLean/MPS/Preparation/Measurement.lean` via `python3 scripts/generate_import_aggregators.py`.
- Blueprint (`blueprint/src/chapter/ch32_*.tex`):
  - Deleted `ch32_log_depth_second_order_overlap.tex` and removed its `\input` from
    `ch32_log_depth_non_normal.tex`, relocating surviving helper tags to
    `ch32_log_depth_ordered_block_overlap.tex` (`lem:ldp_polar_compression_trace`),
    `ch32_log_depth_overlapping_blocks.tex` (`lem:ldp_overlapping_overlaps`), and
    `ch32_log_depth_repeated_overlapping_blocks.tex`
    (`thm:ldp_idempotent_compressed_second_order`, `lem:ldp_repeated_one_block_second_order`).
  - Retired superseded stepping-stone lemmas in `ch32_log_depth_non_normal.tex`
    (`thm:ldp_approximation_error_orthogonal_blocks` → concise `lem:ldp_orthogonal_block_states`
    retaining surviving `OrthogonalBlockSum.lean` declarations),
    `ch32_log_depth_repeated_blocks.tex`
    (`thm:ldp_approximation_error_repeated_orthogonal_blocks` → concise
    `lem:ldp_repeated_block_state_orthogonal` retaining `copyApproxVector_repeatedBlockSum`),
    `ch32_log_depth_overlapping_blocks.tex`
    (`thm:ldp_approximation_error_overlapping_corrected`,
    `thm:ldp_approximation_error_overlapping_weights`),
    `ch32_log_depth_complex_weights.tex` (`thm:ldp_approximation_error_complex_weights` and the
    orthogonal-block clause of `thm:ldp_approximation_error_one_copy`), and
    `ch32_log_depth_long_range.tex` (`thm:ldp_orthogonal_blocks_measurement`,
    `thm:ldp_repeated_block_measurement`, `thm:ldp_long_range_measurement_depth`), and updated
    cross-references in `ch32_log_depth_overlapping_measurement.tex`.
- Updated `docs/paper-gaps/{mswc24_measurement_preparation_scope,mswc24_block_form_mixed_overlap,mswc24_repeated_block_corrected_state,mswc24_multiplicity_fixed_point}.tex`,
  `docs/paper-gaps/README.md`, and `docs/glossary.md`.
