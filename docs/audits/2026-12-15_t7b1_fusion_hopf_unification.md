# Audit: Unify Single-Block Hopf Machinery onto `MultiBlockWeakHopfData` (Wave `T-7b1`)

**Date:** 2026-12-15
**Scope:** `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/`

## Summary

Retired the superseded single-block Hopf-algebra parallel stack
(`FusionHopfAntipode.lean`, `FusionHopfDualCointegral.lean`, and the
`SingleBlockHopfData` structure) by specializing the canonical multi-block
weak-Hopf development (`MultiBlockWeakHopfData` together with ENO Theorem 2.3
global-dimension positivity in `FusionMultiBlockGlobalDimPos.lean`) to `s = 1`.

## Removed Modules and Declarations

- Deleted `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionHopfAntipode.lean`:
  removed `SingleBlockIdx`, `singleBlockUnit`, `singleBlockDual`,
  `singleBlockUnit_apply_eq_ite`, `singleBlockDual_singleBlockUnit`,
  `singleBlockBlockBasis`, `singleBlockBlockBasis_apply`,
  `singleBlockLinearMap_apply_eq_sum`, `singleBlockUnitIdx`,
  `singleBlockCounit`, `singleBlockIntegral`, `singleBlockPairC`,
  `singleBlockPairB`, `singleBlockPairB'`, `singleBlockDualCast`,
  `singleBlockCoprodLM`, `singleBlockDualCoordLM`,
  `singleBlockDualCoordLM_apply`, `singleBlockCoprod_integral_apply`,
  `singleBlockCoprod_mul`, `exists_singleBlockPairC_inv`,
  `exists_singleBlockZigzag_gamma`, and the `SingleBlockHopfData` namespace
  (`SingleBlockHopfData`, `coprodCoeff`, `pairCDual`, `pairCDualInv`, `gMat`,
  `gMatInv`, `antipodeLM`, `antipodeInvLM`, and their single-block lemmas).
- Deleted `TNLean/MPS/Symmetry/MPOSymmetry/PhaseClassification/FusionHopfDualCointegral.lean`:
  removed `exists_pow_eq_of_ne_zero`,
  `trace_mul_trace_pow_pred_of_pow_eq_one`, and the remaining single-block
  Hopf cointegral/Fourier declarations (`convDual`, `leftCoint`, `rightCoint`,
  `thetaL`, `leftCoint_eq_rightCoint`, etc.).
- Replaced `SingleBlockHopfData.hasHaarCointegral_of_pos` in
  `FusionHopfCointegral.lean` with
  `MultiBlockWeakHopfData.hasSingleBlockHaarCointegral_of_pos`, backed by the
  focused `s = 1` specialization module `FusionSingleBlockWeakHopf.lean`.

## Relocated Declarations

- Moved `MPSTensor.MPOSymmetry.trace_eq_finrank_range_of_mul_self` from
  `FusionHopfAntipode.lean` to `FusionMultiBlockGlobalDimPos.lean` (updating
  its internal `Matrix.toLin'` reference to `Matrix.mulVecLin` to eliminate
  Mathlib deprecation warnings).

## Preserved Public API

Every public unconditional theorem in `FusionHopfCointegral.lean`
(`eq_zero_or_forall_pos_of_isFusionRing`, `hasHaarCointegral_of_isFusionRing`,
`haarCoupledPentagonLocus_eq_coupledPentagonLocus_of_isFusionRing`,
`exists_open_nhds_gaugeEquiv_of_mem_coupledPentagon_of_isFusionRing`,
`locallyRigidSingleBlockLSymbols_coupledPentagonLocus_of_isFusionRing`,
`closure_orbit_inter_coupledPentagon_eq_of_isFusionRing`,
`FusionPointwiseNormalMPSGroundPath.singleBlockLSymbolGaugeEquiv_endpoints_of_isFusionRing`,
`FusionPointwiseNormalMPSGroundPath.actionLMatrixGaugeEquiv_embedded_endpoints_of_isFusionRing`,
`FusionPointwiseNormalMPSGroundPath.actionLMatrixGaugeEquiv_embedded_endpoints_of_isNormal_isFusionRing`,
`IsSameFusionMPOPointwiseExactMPSPhaseWithF.actionLMatrixGaugeEquiv_of_isFusionRing`,
`exists_nonUnitarizable_hasHaarCointegral_z2`) is preserved with identical
type signatures.

## Rationale

TNLean does not maintain `@[deprecated]` compatibility aliases for superseded
parallel stacks (`CLAUDE.md`, `docs/project_conventions.md`). All single-block
pairing, antipode, coalgebra anti-homomorphism, dual-convolution, cointegral,
Fourier-transform, and modular-element results are instances of
`MultiBlockWeakHopfData` at `s = 1`, and global-dimension positivity
(`hasNonzeroMultiBlockGlobalDim_of_isFusionRing`) discharges unimodularity in
a few lines without duplicating the Weyl-unitarian trick.
