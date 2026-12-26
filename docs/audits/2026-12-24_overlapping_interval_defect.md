# One estimate for the projection defect of overlapping intervals

**Date.** 2026-12-24.
**Area.** `TNLean/MPS/ParentHamiltonian/{ProjectorDefect,BoundaryMap,BlockGroundSpace/Sector}`.

## What was there

The bound on `‖G_last G_first − G‖` for the ground-space projections of two overlapping
intervals was proved three times:

- for one primitive tensor, through the overlap families and aggregate boundary matrices of
  Fannes, Nachtergaele and Werner (1992), Lemma 6.2;
- for a direct sum of inequivalent primitive tensors, block by block, with a comparison between
  the projection onto a sum of subspaces and the sum of the projections;
- for a periodic tensor whose last interval is not a multiple of the period, through rectangular
  boundary matrices, their supported Gram inverses and the projections of the residual windows.

The third route was also used to give every long ground-space vector of a periodic tensor a
boundary matrix of comparable norm.

## What it is

Cut the chain into intervals of lengths `K, M, Q`. A vector of the first ground space has the
boundary matrices `Y_w A^u` on the middle interval, a vector of the last one has `A^w X_u`, and a
vector of the whole one has `A^w Z A^u`. For the limiting inner product of the middle boundary map,
the first two families are exactly orthogonal relative to the third. So the defect is at most the
relative error `a` of the middle boundary map divided by its lower bound `c`, for all `K` and `Q`.

- `MPSTensor.norm_overlapping_groundProjection_defect_le` is this estimate.
- `MPSTensor.exists_sector_form` says that the hypothesis holds, with `a → 0`, for pairwise
  inequivalent primitive sectors.
- `MPSTensor.eventually_groundProjection_defect_le_of_primitive_sectors` combines the two. Direct
  sums and periodic tensors with an arbitrary last interval are instances.
- `MPSTensor.exists_eventually_boundary_lift_of_primitive_sectors` gives the boundary matrices of
  comparable norm.
- `MPSTensor.wholeIncrement_groundProjection_defect_le_mixing_div_lower` is the case of one
  sector. Its coefficient `a/a₋` is smaller than the published `a(1+a)/a₋`, which is kept as a
  corollary with its earlier name.

The six repetitions of the case distinction "equal or unequal bond dimensions" for the mixed
transfer map are now `MPSTensor.mixedMapSpectralRadius_lt_one_of_inequivalent_of_irreducible_TP`
at four of the call sites.

## Hypotheses that were dropped

- left canonicity in the four `wholeIncrement_groundProjection_defect_le_fnw*` theorems with a
  fixed length;
- a nonempty last interval in `eventually_toTensorFromBlocks_projector_defect_le`;
- the adjoint intertwiner, the tail Gram projections `Q` and the nonzero bond dimension in
  `residual_cover_projection_defect_tendsto_zero_of_primitive_resolution`, and `Q` in its
  consumers. The two existence theorems for primitive resolutions no longer produce `Q`.

## Removed declarations

No consumer remained in Lean, the blueprint, the paper-gap notes, the glossary or the scripts.
The names are proof steps of the three routes, so no aliases were left.

- `BlockGroundSpace/Sector/PeriodicGroundSpaceIndependence.lean`: `residualBoundaryEmbeddingES`,
  `residualBoundaryEmbeddingES_apply`, `blockedResidualBoundaryMapES_eq_groundSpaceMapES_comp`.
- `BlockGroundSpace/Sector/PeriodicPrimitiveGroundSpace.lean`:
  `exists_hasComplementaryFixedPointGap_groundSpaceDecomposition`.
- `BlockGroundSpace/Sector/PeriodicResidualGroundSpace.lean`: `blockedResidualBoundaryMap`,
  `blockedResidualBoundaryMap_eq_groundSpaceMap_mul_conjTranspose`,
  `groundSpace_eq_iSup_range_blockedResidualBoundaryMap`, `blockedResidualBoundaryMapES`,
  `blockedResidualBoundaryMapES_frobeniusEquivEuclidean_apply`,
  `map_groundSpace_eq_iSup_range_blockedResidualBoundaryMapES`,
  `exists_stepOrbit_residualGroundSpaceDecomposition`.
- `BlockGroundSpace/Sector/ResidualBoundaryGram.lean`: `correlatedTailMapES`,
  `boundaryFamilyEquiv_correlatedTailMapES_apply`, `inner_correlatedTailMapES`,
  `sum_word_conjTranspose_cyclic_projection_mul_word`,
  `norm_correlatedTailMapES_le_one_of_wordGram_eq_projection`,
  `blockedResidualBoundaryMapES_adjoint_comp_self`, `residualBoundaryGramLimit`,
  `norm_blockedResidualBoundaryMapES_gram_sub_limit_le`, `correlatedTailMapES_adjoint_apply`,
  `residualBoundaryGramLimit_frobeniusEquivEuclidean_apply`,
  `norm_correlatedTailMapES_le_one_of_cyclic_support`,
  `residualBoundaryGramLimit_apply_of_cyclic_support`,
  `residualBoundaryGram_sub_limit_norm_sq_le_geometric`, `stepOrbitProjection_self`,
  `exists_cyclic_residualBoundaryGram_bound`,
  `sum_word_conjTranspose_inverseCyclic_projection_mul_word`.
- `BlockGroundSpace/Sector/ResidualBoundaryGramInverse.lean`: `rectangularRightGramMetric`,
  `rectangularRightGramMetric_apply`, `rectangularRightGramMetric_isUnit`,
  `rectangularRowProjection`, `rectangularRowProjection_apply`,
  `rectangularRowProjection_isStarProjection`, `correlatedTailMapES_adjoint_comp_apply`,
  `rectangularRightGramMetric_inverse_apply`,
  `correlatedTailMapES_adjoint_comp_eq_rowProjection`,
  `rectangularRightGramMetric_commute_rowProjection`,
  `rectangularRightGramMetric_isSelfAdjoint`, `correlatedTailMapES_comp_rowProjection`,
  `blockedResidualBoundaryMapES_comp_rowProjection`,
  `residualBoundaryGramLimit_eq_rightMetric_comp_rowProjection`,
  `residualBoundaryGramExtension`, `residualBoundaryGramInverse`,
  `residualBoundaryGramExtension_sub_rightMetric`,
  `residualBoundaryGramInverse_properties_of_small_error`,
  `norm_blockedResidualBoundaryMapES_sq_le_rightMetric_add_gram_error`,
  `eventually_residualBoundaryGramInverse_properties`,
  `norm_residualBoundaryGramInverse_sub_limit_le`,
  `residualBoundaryGramInverse_sub_limit_tendsto_zero`.
- `BlockGroundSpace/Sector/ResidualBoundaryOverlap.lean`:
  `inner_blockedResidualBoundaryMapES_eq_sum_groundSpaceMapES`,
  `norm_inner_blockedResidualBoundaryMapES_le_of_prefix_bound`,
  `eventually_norm_inner_blockedResidualBoundaryMapES_le_of_inequivalent`,
  `tendsto_norm_residual_sector_projection_sum_sub_iSup_zero`,
  `exists_residual_primitive_projection_sum`.
- `BoundaryMap/BlockGroundSpaceOverlap.lean`:
  `eventually_norm_inner_map_groundSpace_le_of_mixed_gap`.
- `BoundaryMap/SpectatorBoundaryGram.lean`: `boundaryFamilyFiber`,
  `boundaryFamilyFiber_eq_frobeniusEquivEuclidean`, `boundaryFiberwiseMap`,
  `boundaryFiberwiseMap_apply_apply`, `boundaryFamilyFiber_boundaryFiberwiseMap`,
  `boundaryFamilyEquiv_boundaryFiberwiseMap_apply`, `boundaryFiberwiseMap_comp`,
  `boundaryFiberwiseMap_id`, `boundaryFiberwiseMap_sub`, `inner_boundaryFiberwiseMap`,
  `norm_boundaryFiberwiseMap_le`.
- `BoundaryMap/SpectatorOverlap.lean`: `norm_inner_le_of_middle_map_groundSpace`,
  `norm_inner_leftBoundaryMapES_le`, `norm_inner_reassocTailBoundaryMapES_le`,
  `norm_inner_left_reassocTailBoundaryMapES_le`.
- `ProjectorDefect/BlockIntervalDefectDecay.lean`:
  `norm_iSup_map_groundSpace_sub_comp_le_of_overlapMatrix`,
  `eventually_iSup_map_groundSpace_projector_defect_le`,
  `eventually_iSup_map_groundSpace_projector_defect_le_of_inequivalent`.
- `ProjectorDefect/C3Threshold.lean`: `eventually_wholeIncrement_groundProjection_defect_le`.
- `ProjectorDefect/FNWAggregateOrthogonality.lean`: `fnwBoundaryRange`,
  `norm_inner_fnwLeftOverlapAggregate_le_familyNorm`,
  `norm_inner_fnwRightOverlapAggregate_le_familyNorm`,
  `norm_fnwLeftOverlapAggregate_le_familyNorm`, `norm_fnwRightOverlapAggregate_le_familyNorm`,
  `norm_fnwLeftOverlapAggregate_le_div_sqrt_lowerBoundary`,
  `norm_fnwRightOverlapAggregate_le_div_sqrt_lowerBoundary`,
  `norm_inner_fnwOverlapAggregates_le_sq_div_lowerBoundary`,
  `norm_inner_fnwOverlapMaps_le_linear_add_quadratic`.
- `ProjectorDefect/FNWOverlapCoordinates.lean`: `FNWBoundaryFamilySpace`,
  `fnwThreeBlockConfigEquiv`, `fnwThreeBlockConfigEquiv_apply`,
  `fnwThreeBlockConfigEquiv_symm_apply_apply`, `fnwLeftOverlapMap`, `fnwRightOverlapMap`,
  `fnwLeftOverlapMap_apply_append`, `fnwRightOverlapMap_apply_append`,
  `fnwLeftFullGroundFamily`, `fnwRightFullGroundFamily`, `fnwLeftFullGroundFamily_apply`,
  `fnwRightFullGroundFamily_apply`, `fnwBoundaryMapCLM_append_eq_leftWord`,
  `fnwBoundaryMapCLM_append_eq_rightWord`, `fnwLeftOverlapMap_fullGroundFamily`,
  `fnwRightOverlapMap_fullGroundFamily`, `fnwLeftMiddleBoundary`, `fnwRightMiddleBoundary`,
  `inner_fnwLeftOverlapMap_fnwRightOverlapMap`,
  `inner_conjTranspose_mul_mul_conjTranspose_eq_aggregateSummands`, `fnwLeftOverlapAggregate`,
  `fnwRightOverlapAggregate`, `sum_inner_overlapFibers_eq_inner_aggregates`,
  `inner_overlap_sub_inner_aggregates`, `fnwTransferMap_pow_one`,
  `trace_mul_fnwTransferMap_pow`, `fnwLeftOverlapAggregate_fullGroundFamily`,
  `fnwRightOverlapAggregate_fullGroundFamily`, `sum_norm_sq_conjTranspose_evalWord_mul`,
  `sum_norm_sq_mul_conjTranspose_evalWord`, `norm_fnwLeftFullGroundFamily`,
  `norm_fnwRightFullGroundFamily`, `sum_norm_sq_fnwLeftMiddleBoundary`,
  `sum_norm_sq_fnwRightMiddleBoundary`.
- `ProjectorDefect/FNWOverlapEstimate.lean`: `norm_inner_overlap_sub_inner_aggregates_le`,
  `norm_fnwLeftOverlapMap_sq`, `norm_fnwRightOverlapMap_sq`,
  `fnwLowerBoundaryConstant_mul_familyNorm_sq_le_leftOverlap`,
  `fnwLowerBoundaryConstant_mul_familyNorm_sq_le_rightOverlap`,
  `sqrt_fnwLowerBoundaryConstant_mul_familyNorm_le_leftOverlap`,
  `sqrt_fnwLowerBoundaryConstant_mul_familyNorm_le_rightOverlap`,
  `fnwLowerBoundaryConstant_mul_familyNorms_le_overlapNorms`,
  `norm_inner_overlap_sub_inner_aggregates_le_familyNorms`,
  `norm_inner_overlap_sub_inner_aggregates_le_div_lowerBoundary`.
- `ProjectorDefect/Residual/ResidualWindowCancellation.lean`:
  `rectangularRightGramMetric_inverse_comp_correlatedTailMapES_adjoint`,
  `inner_residualWindow_limitingMixedGramIntertwining`,
  `inner_residualWindow_centeredMixedGram_eq_gramError`.
- `ProjectorDefect/Residual/ResidualWindowCoordinates.lean`:
  `norm_sum_isometric_range_projection_sub_iSup_le`, `rectangularBoundaryFamilyFiberₗ`,
  `residualWindowRightVirtualMapES`, `residualWindowRightMapES`, `residualWindowLeftMapES`,
  `residualWindowMapES`, `residualWindowRightMapES_comp_rightVirtualMapES`,
  `residualWindowLeftMapES_correlatedTailFamily`, `inner_residualWindowRightMapES_leftMapES`,
  `residualWindowConfigEquiv`, `residualWindowMapES_eq_reindex_blockedResidualBoundaryMapES`.
- `ProjectorDefect/Residual/ResidualWindowCrossOverlap.lean`:
  `norm_inner_residualWindowRightMapES_leftMapES_le_of_prefix_bound`,
  `norm_residualWindowRightMapES_projection_comp_leftMapES_projection_le`,
  `eventually_norm_residualWindow_cross_projection_le_of_inequivalent`,
  `residualWindow_cross_projection_tendsto_zero_of_inequivalent`.
- `ProjectorDefect/Residual/ResidualWindowFullSectorSum.lean`:
  `tendsto_norm_residualWindow_sector_projection_sum_sub_iSup_zero`,
  `iSup_range_residualWindowMapES_eq_reindex_map_groundSpace`,
  `iSup_range_residualWindowMapES_eq_reindex_map_groundSpace_cover`.
- `ProjectorDefect/Residual/ResidualWindowGram.lean`:
  `residualWindowRightMapES_adjoint_comp_self`, `residualWindowLeftMapES_adjoint_comp_self`,
  `norm_residualWindowRightMapES_le`, `residualWindowLeftMapES_comp_correlatedTailMapES`,
  `norm_residualWindowRightMapES_gram_sub_limit_le`, `residualWindowMapES_adjoint_comp_self`.
- `ProjectorDefect/Residual/ResidualWindowJointProjectionDecay.lean`:
  `tendsto_norm_residualWindow_joint_projection_comp_sub_zero`.
- `ProjectorDefect/Residual/ResidualWindowLeftGroundSpace.lean`:
  `residualWindowLeftMapES_blockTensor_eq_reindex_leftBoundaryMapES`,
  `iSup_range_residualWindowLeftMapES_eq_of_map_groundSpace_eq_iSup`,
  `iSup_range_residualWindowLeftMapES_eq_reindex_leftBoundaryMapES`,
  `iSup_range_residualWindowLeftMapES_eq_reindex_cover_leftBoundaryMapES`.
- `ProjectorDefect/Residual/ResidualWindowLeftSectorSum.lean`: `residualWindowLeftConfigEquiv`,
  `residualWindowLeftMapES_eq_fiberwise`,
  `norm_residualWindowLeft_sector_projection_sum_sub_iSup_le`,
  `eventually_norm_residualWindowLeft_sector_projection_sum_sub_iSup_le`,
  `tendsto_norm_residualWindowLeft_sector_projection_sum_sub_iSup_zero`.
- `ProjectorDefect/Residual/ResidualWindowMixedGramDecay.lean`:
  `sum_evalWord_frobenius_norm_sq_of_leftCanonical`,
  `norm_residualWindowRightVirtualMapES_le_sqrt`, `residualWindowMixedGramResidualES`,
  `residualWindowMixedGramResidual_tendsto_zero`.
- `ProjectorDefect/Residual/ResidualWindowOverlapFactors.lean`:
  `residualWindowLeftOverlapFactorES`, `residualWindowRightOverlapFactorES`,
  `boundaryFamilyEquiv_residualWindowLeftOverlapFactorES_apply`,
  `boundaryFamilyEquiv_residualWindowRightOverlapFactorES_apply`,
  `norm_residualWindowLeftOverlapFactorES_le`, `norm_residualWindowRightOverlapFactorES_le`,
  `residualWindow_centeredMixedGram_eq_overlapFactors`,
  `norm_residualWindow_centeredMixedGram_le`.
- `ProjectorDefect/Residual/ResidualWindowProjectorCancellation.lean`:
  `residualWindow_supported_projector_factorization`,
  `residualWindow_projection_comp_sub_tendsto_zero`.
- `ProjectorDefect/Residual/ResidualWindowRightGroundSpace.lean`: `residualCoverConfigEquiv`,
  `residualCoverConfigEquiv_apply`,
  `iSup_range_residualWindowRightMapES_eq_reindex_reassocTailBoundaryMapES`.
- `ProjectorDefect/Residual/ResidualWindowRightSectorSum.lean`: `residualBoundaryConfigEquiv`,
  `residualWindowRightMapES_eq_fiberwise`,
  `tendsto_norm_isometric_residual_sector_projection_sum_sub_iSup_zero`,
  `tendsto_norm_residualWindowRight_sector_projection_sum_sub_iSup_zero`.
