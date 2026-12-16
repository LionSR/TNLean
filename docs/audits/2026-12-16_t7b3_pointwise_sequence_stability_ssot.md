# Audit: Wave T-7b3 — Collapse Single-Block Pointwise Sequence Stability onto Multi-Block SSOT

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/`

## Summary

Wave T-7b3 retires the single-block (`s = 1`) pointwise sequence-stability duplicate
`FusionPointwiseSequenceStability.lean` (987 LOC) and collapses
`FusionPointwisePhaseInvariance.lean` (731 → 686 LOC) onto the general multi-block
(`s ≥ 1`) SSOT in `MultiBlockPointwisePhaseInvariance.lean`, while preserving 100% of
public theorem signatures and adding zero extra hypotheses to
`FusionPointwiseNormalMPSGroundPath` (no `Kraus.IsUnital` on interior ground-line
witnesses).

## Deleted Lean Module (1 file)

1. `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionPointwiseSequenceStability.lean`
   (987 LOC) — retired 4 single-block declarations that had zero callers outside
   `FusionPointwisePhaseInvariance.lean` and are exact `s = 1` specializations of the
   general multi-block stack:
   - `regauge_singleBlock_isBiorthogonal` → superseded by
     `IsBiorthogonalDecomposition.blockMultGauge` (`ActionLMatrixGaugeEquiv.lean`).
   - `fixedPoint_of_exact_action` → superseded by
     `fixedPoint_of_exact_multiBlock_action` (`MultiBlockActionBasisConvergence.lean`).
   - `singleBlockLSymbolGaugeEquiv_of_isNormal_exact_decompositions` → superseded by
     `multiBlockLSymbolGaugeEquiv_of_same_blocks` /
     `actionLMatrixPermGaugeEquiv_of_same_multiBlockGroundSpace`
     (`MultiBlockSameGroundSpaceInvariance.lean`).
   - `eventually_exists_regauged_actionLMatrix_tendsto_of_tendsto_unital` → superseded by
     `exists_perm_regauged_tendsto_multiBlockActionLMatrix_of_uniform_gap`
     (`MultiBlockPointwiseSequenceStability.lean`) and
     `MultiBlockFusionPointwiseNormalMPSGroundPath.exists_subseq_perm_regauged_tendsto`
     (`MultiBlockPointwisePhaseInvariance.lean`).

## Faithfulness-Preserving `s = 1` Delegation & Import Decoupling

- `FusionPointwisePhaseInvariance.lean`:
  - Added `isUniqueGroundLine_iff_isMultiBlockGroundSpace_one` and
    `FusionPointwiseNormalMPSGroundPath.toMultiBlock`, which unitalizes each interior
    normal witness via `exists_unital_normal_of_normal`, transports `(VA, WA)` across
    `GaugePhaseEquiv` via `exists_exact_action_lMatrix_eq_of_gaugePhaseEquiv`, and
    discharges `BlocksNotGaugePhaseEquiv` vacuously at `s = 1`.
  - Delegated `FusionPointwiseNormalMPSGroundPath.exists_regauged_subsequence_path` to
    `Q.toMultiBlock.exists_subseq_perm_regauged_tendsto`, using the unital-free witness
    equivalence conjunct to match non-unital endpoints `(A₀, VA₀, WA₀)` and
    `(A₁, VA₁, WA₁)` with zero extra hypotheses on `FusionPointwiseNormalMPSGroundPath`.
- Import-graph cleanup:
  - Moved `RealizedSingleBlockLSymbols` (12 lines, identical signature and namespace) to
    `FusionPointwiseSpectralBasis.lean` so `SingleBlockCoupledPentagon.lean` no longer
    imports `FusionPointwisePhaseInvariance.lean`.
  - Broke the two stray multi-block → single-block reverse imports in
    `MultiBlockActionBasisConvergence.lean` (swapped `FusionPointwiseSequenceStability`
    for `Anomaly.LSymbolSequenceStability` + `FusionPointwiseSpectralBasis`) and
    `MultiBlockPointwisePhaseInvariance.lean` (swapped `FusionPointwisePhaseInvariance`
    for `GappedInteractionPath` + `InjectiveTracePreservingGauge`, deduplicating
    private `mb_exists_faithful_adjoint_density'` onto
    `exists_faithful_adjoint_density_of_isNormal_unital`).
  - Added direct imports in `MultiBlockSameGroundSpaceInvariance.lean`
    (`ExactMPSPhaseGaugeInvariance`), `FusionPointwisePhaseClassification.lean`, and
    `FusionSingleBlockOcneanuRigidity.lean` (`FusionPointwisePhaseInvariance`) previously
    received transitively through `SingleBlockCoupledPentagon`.

## Blueprint & Paper-Gap Synchronization

- Retired `lem:mpo_cap_fusion_sequence_stability` in
  `blueprint/src/chapter/ch30_mpo_phase_capstone.tex`, updated
  `thm:mpo_cap_fusion_pointwise_invariance` to include `toMultiBlock` and
  `isUniqueGroundLine_iff_isMultiBlockGroundSpace_one`, and redirected its proof to
  `lem:mpo_mb_pointwise_subseq_and_clopenness` and `def:mpo_mb_pointwise_ground_path`.
- Removed stale `lem:mpo_cap_fusion_sequence_stability` from `\uses{...}` in
  `blueprint/src/chapter/ch30_mpo_multi_block_pointwise_stability.tex`.
- Updated `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex` to remove retired
  `FusionPointwiseSequenceStability` citations and point to the multi-block SSOT modules.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead
declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All four retired declarations had zero callers outside
`FusionPointwisePhaseInvariance.lean`.
