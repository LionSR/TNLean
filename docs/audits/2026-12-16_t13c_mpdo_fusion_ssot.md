# Audit: Wave T-13c — Retire Superseded 7-File BNT Triple/Fourfold Fusion Prototype onto `CompleteZipperFusionFamily` SSOT

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/MPDO/Fusion/`, `TNLean/MPS/MPDO/TopologicalForm/TopologicalProjectors.lean`

## Summary

Wave T-13c retires the superseded 7-file, 2,364-LOC opposite-orientation, selector-conditional,
pentagon-free BNT triple- and fourfold-fusion prototype stack in `TNLean/MPS/MPDO/Fusion/` onto the
canonical source-oriented `CompleteZipperFusionFamily` + `BlockedCompleteZipper` SSOT
(`TNLean/MPS/Operator/Fusion/CompleteZipperFusion*.lean` and
`TNLean/MPS/MPDO/Fusion/BlockedCompleteZipper.lean`).

Across the entire repository, the only live Lean callers of the 7-file stack
(`TopologicalProjectors.lean` and `BlockedCompleteZipper.lean`) consumed a single two-fold pair
coisometry theorem (`fusionIsometry_mul_conjTranspose_eq_one_of_bnt_of_lengthIndependent`), which
uses zero triple-fusion declarations. Relocating this theorem (and its selector-word helper
`fusionIsometry_mul_conjTranspose_eq_one_of_lengthIndependent_of_selectorWords`) into
`BlockedBNTFusionIsometries.lean` and adding unconditional unitarity of `printedFMatrix` when
`fusionAnalysis = fusionSynthesisᴴ` in `BlockedCompleteZipper.lean` eliminates the entire 7-file
prototype (~−2,100 net Lean LOC) while strictly strengthening the surviving SSOT.

## Relocated & Added Lean Declarations

- **`TNLean/MPS/MPDO/Fusion/BlockedBNTFusionIsometries.lean`** (246L → 441L): absorbed the two live
  two-fold pair-coisometry theorems from `BNTTripleFusionSeparation.lean` under their exact existing
  names (`MPOTensor.BNTFusionIsometryFamily.fusionIsometry_mul_conjTranspose_eq_one_of_lengthIndependent_of_selectorWords`
  and `MPOTensor.BNTFusionIsometryFamily.fusionIsometry_mul_conjTranspose_eq_one_of_bnt_of_lengthIndependent`),
  together with their two private helpers (`kraus_evalWord_ofFn_eq_prod`,
  `sum_sum_smul_blockDiagonal'_one_kronecker`).
- **`TNLean/MPS/MPDO/Fusion/BlockedCompleteZipper.lean`** (292L → 377L): dropped the
  `BNTTripleFusionSeparation` import and added:
  - `MPOTensor.BNTFusionIsometryFamily.blockedFusionAnalysis_eq_conjTranspose_synthesis`
  - `MPOTensor.CompleteZipperFusionFamily.inversePrintedFMatrix_eq_conjTranspose`
  - `MPOTensor.CompleteZipperFusionFamily.printedFMatrix_mul_conjTranspose_eq_one`
  - `MPOTensor.CompleteZipperFusionFamily.conjTranspose_mul_printedFMatrix_eq_one`
- **`TNLean/MPS/MPDO/TopologicalForm/TopologicalProjectors.lean`**: updated import from
  `BNTTripleFusionSeparation` to `BlockedBNTFusionIsometries`.

## Deleted Lean Modules & Retired Declarations (7 files, 2,364 LOC)

1. **`TNLean/MPS/MPDO/Fusion/BNTFourfoldFusionIndices.lean`** (203L, 0 Lean callers) — retired
   Cartesian bond-coordinate reassociation scaffolding (`FourfoldLeftAssocBondIndex`,
   `FourfoldLeftInnerBondIndex`, `FourfoldMiddleBondIndex`, `FourfoldRightAssocBondIndex`,
   `FourfoldPairBondIndex`, `fourfoldLeftAssocToLeftInnerBondEquiv`,
   `fourfoldLeftInnerToMiddleBondEquiv`, `fourfoldMiddleToRightAssocBondEquiv`,
   `fourfoldLeftAssocToPairBondEquiv`, `fourfoldPairToRightAssocBondEquiv`,
   `fourfoldBondReassociation_threeEdge_eq_twoEdge`, `fourfoldLeftAssocToLeftInnerBondMatrix`,
   `fourfoldLeftInnerToMiddleBondMatrix`, `fourfoldMiddleToRightAssocBondMatrix`,
   `fourfoldLeftAssocToPairBondMatrix`, `fourfoldPairToRightAssocBondMatrix`,
   `fourfoldBondMatrix_threeEdge_eq_twoEdge`). Superseded by the true fourfold fusion trees and
   pentagon identity in `CompleteZipperFusionFourfold.lean` / `CompleteZipperFusionPentagon.lean`.
2. **`TNLean/MPS/MPDO/Fusion/BNTLeftTripleFusion.lean`** (346L) — retired `leftFusionIsometry`,
   `leftFusionIsometry_isometry`, `leftFusion_apply`, and their private helpers (`kronecker_sum_mulTensor`,
   `pairBondEquiv`, `tripleMultEquiv`, `tripleFlattenEquiv`, `fuseFirstTwoStep`,
   `fuseFirstTwoStep_isometry`, `fuseFirstTwoStep_apply`, `blockPiece`, `blockPiece_isometry`,
   `blockPiece_apply`, `tripleFlatten_blockDiagonal'`, `pairBond_sum_blockDiagonal`,
   `blockDiagonal'_blockPiece_isometry`). Sole callers were `BNTFinalSectorFusion` and
   `BNTTripleFusionComparison`.
3. **`TNLean/MPS/MPDO/Fusion/BNTRightTripleFusion.lean`** (331L) — retired `rightFusionIsometry`,
   `rightFusionIsometry_isometry`, `rightFusion_apply`, and their private helpers
   (`kronecker_sum_mulTensor_right`, `lastPairBondEquiv`, `rightTripleMultEquiv`,
   `rightTripleFlattenEquiv`, `fuseLastTwoStep`, `fuseLastTwoStep_isometry`,
   `fuseLastTwoStep_apply`, `rightBlockPiece`, `rightBlockPiece_isometry`,
   `rightBlockPiece_apply`, `lastPair_sum_blockDiagonal`, `rightTripleFlatten_blockDiagonal'`,
   `blockDiagonal'_rightBlockPiece_isometry`). Sole callers were `BNTFinalSectorFusion` and
   `BNTTripleFusionComparison`.
4. **`TNLean/MPS/MPDO/Fusion/BNTTripleFusionComparison.lean`** (238L) — retired the
   opposite-orientation comparison (`LeftTripleFusionIndex`, `RightTripleFusionIndex`,
   `tripleFusionComparison`, `tripleFusionComparison_mul_conjTranspose`,
   `conjTranspose_mul_tripleFusionComparison`,
   `tripleFusionComparison_intertwines_of_lengthIndependent`, plus private associator helpers).
   Sole caller was `BNTTripleFusionSeparation`.
5. **`TNLean/MPS/MPDO/Fusion/BNTFinalSectorFusion.lean`** (335L) — retired `LeftFinalMultiplicity`,
   `RightFinalMultiplicity`,
   `card_leftFinalMultiplicity_eq_card_rightFinalMultiplicity_of_lengthIndependent`,
   `LeftFinalIndex`, `RightFinalIndex`, `leftFinalIndexEquiv`, `rightFinalIndexEquiv`,
   `leftFinalRow`, `rightFinalRow`, `leftFinalFusionMap`, `rightFinalFusionMap`,
   `leftFinalFusion_apply`, `rightFinalFusion_apply`, and
   `exists_reindexed_intertwiner_eq_kronecker_one_of_isInjective`. Sole caller was
   `BNTTripleFusionSeparation`.
6. **`TNLean/MPS/MPDO/Fusion/BNTTripleFusionSeparation.lean`** (619L) — relocated the two live
   two-fold pair-coisometry theorems to `BlockedBNTFusionIsometries.lean`, and retired the
   selector-conditional triple-fusion comparison declarations
   (`leftFusionIsometry_mul_conjTranspose_eq_one_of_lengthIndependent_of_selectorWords`,
   `rightFusionIsometry_mul_conjTranspose_eq_one_of_lengthIndependent_of_selectorWords`,
   `tripleFusionComparison_mul_conjTranspose_eq_one_of_lengthIndependent_of_selectorWords`,
   `conjTranspose_mul_tripleFusionComparison_eq_one_of_lengthIndependent_of_selectorWords`,
   `tripleFusionComparison_finalSector_submatrix_eq_zero`,
   `exists_tripleFusionComparison_finalSector_eq_kronecker_one_of_separation`, plus private helpers).
7. **`TNLean/MPS/MPDO/Fusion/BNTFixedFinalUnitarity.lean`** (292L, 0 Lean callers) — retired
   `TNLean.MPS.MPDO.sigmaDiagonal_conjTranspose_mul_eq_one`, `leftTripleFinalEquiv`,
   `rightTripleFinalEquiv`, `leftTripleFinalEquiv_symm_comp`, `rightTripleFinalEquiv_symm_comp`,
   `tripleFusionComparison_finalSector_mul_conjTranspose_eq_one`,
   `conjTranspose_mul_tripleFusionComparison_finalSector_eq_one`, and
   `exists_tripleFusionComparison_finalSector_eq_kronecker_one_and_unitary`. Superseded by the
   unconditional source-oriented unitarity theorems in `BlockedCompleteZipper.lean`.

## Blueprint & Documentation Updates

- Moved the two live full-support one-fusion-layer projector nodes
  (`def:mpdo_full_support_virtual_projector_one_fusion`,
  `thm:mpdo_full_support_virtual_projector_one_fusion`, tagging `TopologicalProjectors.lean`) into
  `blueprint/src/chapter/ch21_mpdo_rfp_fusion_isometries_recursive_density_fusion_layers.tex`,
  retired `blueprint/src/chapter/ch21_mpdo_rfp_fusion_isometries_fixed_final_comparison.tex`, and
  removed its `\input` from `blueprint/src/chapter/ch21_mpdo_rfp_fusion_isometries.tex`.
- Trimmed the retired opposite-orientation triple-fusion comparison nodes from
  `blueprint/src/chapter/ch21_mpdo_rfp_fusion_isometries_product_laws.tex`, retaining the live
  pair-completeness nodes (`def:mpdo_final_label_selector_words`,
  `thm:mpdo_pair_fusion_selector_completeness`, `thm:mpdo_pair_fusion_bnt_completeness`).
- Added `thm:mpdo_complete_zipper_printed_fmove_unitary` (unconditional unitarity of
  `printedFMatrix` when analysis is the adjoint of synthesis) and retired
  `thm:mpdo_fourfold_bond_coordinate_coherence` in
  `blueprint/src/chapter/ch21_mpdo_rfp_fusion_isometries_complete_zipper_coherence.tex`.
- Updated `docs/paper-gaps/cpgsv17_blocked_chi_uniformity.tex`, `docs/library_layers.md`, and
  `docs/tactic_patterns.md` to drop retired `\leanid`/file references and cite the new
  unconditional unitarity declarations.
- Regenerated `TNLean/MPS/MPDO/Fusion.lean` via `python3 scripts/generate_import_aggregators.py`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). The two
live two-fold pair-coisometry theorems kept their exact original names in
`BlockedBNTFusionIsometries.lean`; none of the retired triple/fourfold prototype declarations had
live callers outside the deleted files and generated aggregator.
