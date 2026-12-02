# Submodule Orthogonal-Projection Consolidation Audit (2026-12-02)

Records every TNLean declaration removed (without compatibility aliases, per
`docs/project_conventions.md`) during the consolidation of coordinate-subspace orthogonal
projectors onto QICLean's `Matrix.coordinateRangeProjector` and its nine companion laws in
`QICLean/Analysis/Projection/CoordinateRangeProjector.lean` (initially placed in
`TNLean/Algebra/CoordinateRangeProjector.lean` in `#11151`, then upstreamed verbatim into
`LionSR/QICLean#1406` and deleted from TNLean in lockstep for `#11154`).

Closes `#11145` and `#11154`.

## Deleted Public Declarations and Replacements

All six deleted `MPOTensor.submoduleStarProjectionMatrix*` public declarations lived in
`TNLean/MPS/MPDO/ConcreteDefectGaugingCovariance.lean` (alongside three private declarations
`coordToEuclidean`, `mem_coordToEuclidean_iff`, and `toEuclideanLin_submoduleStarProjectionMatrix`).
The temporary Layer-0 module `TNLean/Algebra/CoordinateRangeProjector.lean` (holding the nine
`Matrix.coordinateRangeProjector_*` companion laws) was then deleted in lockstep with the QICLean
pin bump past `LionSR/QICLean#1406`, where the exact same nine declarations live under the exact
same names in `QICLean/Analysis/Projection/CoordinateRangeProjector.lean`.
All non-`Archive` call sites, blueprint `\lean{...}` tags, and paper-gap `\leanid{...}` citations
have been migrated.

| Removed declaration | Replacement |
|---|---|
| `MPOTensor.submoduleStarProjectionMatrix` | `Matrix.coordinateRangeProjector` (`QICLean/Analysis/Projection/CoordinateRangeProjector.lean`) |
| `MPOTensor.submoduleStarProjectionMatrix_conjTranspose` | `Matrix.coordinateRangeProjector_conjTranspose` (`QICLean/Analysis/Projection/CoordinateRangeProjector.lean`) |
| `MPOTensor.submoduleStarProjectionMatrix_mul_self` | `Matrix.coordinateRangeProjector_mul_self` (`QICLean/Analysis/Projection/CoordinateRangeProjector.lean`) |
| `MPOTensor.submoduleStarProjectionMatrix_mulVec_of_mem` | `(Matrix.coordinateRangeProjector_mulVec_eq_self_iff _ _).mpr` (`QICLean/Analysis/Projection/CoordinateRangeProjector.lean`) |
| `MPOTensor.submoduleStarProjectionMatrix_mulVec_of_orthog` | `Matrix.coordinateRangeProjector_mulVec_of_orthog` (`QICLean/Analysis/Projection/CoordinateRangeProjector.lean`) |
| `MPOTensor.submoduleStarProjectionMatrix_mul_eq_zero` | `Matrix.coordinateRangeProjector_mul_eq_zero` (`QICLean/Analysis/Projection/CoordinateRangeProjector.lean`) |
| `TNLean/Algebra/CoordinateRangeProjector.lean` (all 9 `Matrix.coordinateRangeProjector_*` laws) | Identical 9 declarations in `QICLean/Analysis/Projection/CoordinateRangeProjector.lean` (`LionSR/QICLean#1406`) |

## Refactored Call Sites

1. `TNLean/MPS/MPDO/ConcreteDefectGaugingCovariance.lean` — deleted `section SubmoduleProjection`
   and migrated `prescribedDefectMap`, `prescribedDefectMap_mulVec_defectVec`,
   `star_prescribedDefectMap_mul_self`, and `prescribedDefectMap_isometry_on_defectSubspace` onto
   `Matrix.coordinateRangeProjector` and its laws.
2. `TNLean/MPS/RFP/AppendixBTwoSiteBasicSupport.lean` — defined
   `AppendixBStructuralData.twoSiteBasicSupportProjection` as
   `(Matrix.coordinateRangeProjector (groundSpace hStruct.coreTensor 2)).mulVecLin` and simplified
   `twoSiteBasicSupportProjection_range`, `_eq_complement`, and `_idempotent` to single applications
   of `Matrix.range_coordinateRangeProjector`,
   `Matrix.coordinateRangeProjector_mulVecLin_eq_one_sub_orthogonal`, and
   `Matrix.coordinateRangeProjector_mulVecLin_mul_self`.
3. `TNLean/MPS/RFP/ResidualFamilySupport.lean` — defined `twoSiteBondSupportProjection` as
   `(Matrix.coordinateRangeProjector (groundSpace (directSumTensor B) 2)).mulVecLin` and simplified
   `twoSiteBondSupportProjection_range`, `_eq_complement`, and `_idempotent` onto the same laws.
4. `TNLean/MPS/RFP/AppendixBSupportProjectionCommutation.lean` — deleted the unused private lemma
   `transportedTwoSiteBondProjectionES_range` and reduced
   `transportedTwoSiteBondProjection_eq_support_of_ne` to
   `Matrix.eq_coordinateRangeProjector_mulVecLin_of_isSymmetricProjection`.
5. `TNLean/MPS/RFP/ResidualFamilyCommutation.lean` — deleted the five private Euclidean transport
   declarations (`coefficientEuclideanEnd`, `sectorSupportSumES`, `sectorSupportSumES_eq`,
   `sectorSupportSumES_isSymmetricProjection`, `sectorSupportSumES_range`) and reproved
   `sectorSupportSum_eq_twoSiteBondSupportProjection` directly via
   `Matrix.eq_coordinateRangeProjector_of_range`.

## Retained Continuous-Space Site

`TNLean/MPS/ParentHamiltonian/BulkObservable/BoundaryObservableCompression.lean` was deliberately
left untouched. Its theorems are formulated directly as operator-norm limits of
`ContinuousLinearMap` compositions on `EuclideanSpace ℂ (Fin (N n) → α)` (calling
`ContinuousLinearMap.tendsto_starProjection_comp_sub_smul_zero_of_inverseGram_bound` and
`Submodule.tendsto_norm_iSup_starProjection_comp_zero_of_sector_compressions`) and never pass to a
coordinate matrix or `(ι → ℂ) →ₗ[ℂ] (ι → ℂ)` representation.
