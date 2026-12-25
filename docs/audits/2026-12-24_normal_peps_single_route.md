# One route to the fundamental theorem for normal PEPS

The fundamental theorems for injective tensors, normal tensors on a general graph, the open square
lattice and the torus (arXiv:1804.04964, Sections 3 and 4) had separate proofs of the same steps. One
theorem on two regions joined by a single bond, `IsSingleBondPair.existsUnique_virtualOperation`, now
gives the edge gauge in all cases. The injective theorem and the square-lattice theorem are derived from
the theorem on a general graph. The statement of `fundamentalTheorem_PEPS` is unchanged.

## Replacements

| Removed | Replacement |
|---|---|
| `gaugeConsistency`, `fundamentalTheorem_PEPS_of_bondDim` | `fundamentalTheorem_PEPS` |
| `GaugeConsistencyConnectivityCounterexample.gaugeConsistencyStatement_false` | `GaugeConsistencyConnectivityCounterexample.fundamentalTheoremPEPS_false_without_connectivity` |
| `exists_stateCoeff_ne_zero` | `exists_stateCoeff_ne_zero_of_regionInjective` |
| `prod_perVertexScalar_eq_one` | `prod_perVertexScalar_eq_one_of_regionInjective` |
| `exists_edgeGaugeFamily`, `exists_regionEdgeGauge_of_coherentFrames` | `exists_regionEdgeGauge_of_blockingData` |
| `post_absorption_edge_insertion_equality` | `edgeInsertedCoeff_eq_applyGauge_of_region` |
| `one_vertex_complement_comparison` | `two_injective_tensor_insertion_comparison` |
| `bondDim_apply_eq_of_coherentFrames` | `bondDim_apply_eq_of_blockingData` |
| `torusAbsorbedGauge_unique_scalar_of_region` | `absorbedGauge_unique_scalar_of_region` |
| `existsUnique_virtualOperation_of_horizontalStaircaseEndPair` | `IsSingleBondPair.existsUnique_virtualOperation` with `isSingleBondPair_horizontalStaircaseEndWindows` |
| `exists_windowScalar_of_interiorAbsorbed` | `exists_vertexScalar_of_comparisonRegion` |

The replacements for vertex-injective tensors are stated for injective regions. With nonzero bonds,
`regionBlockedTensorInjective_of_isVertexInjective` supplies that hypothesis.

Modules removed from `Tensor/Network`, `Tensor/Region` and `Injectivity/Region` had no use outside the
former edge-by-edge route. Uses were checked in this repository only.

## All removed public declarations

Names are relative to `TNLean.PEPS`. A declaration absent from the table above served only a removed proof
and has no replacement.

`FundamentalTheorem/ConnectedGraph/NormalGeneralFundamentalTheorem.lean`:
`edgeAbsorbed_of_perVertex_card`.

`FundamentalTheorem/ConnectedGraph/NormalPhysicalSymmetry.lean`:
`physicalDim_pos_of_nonempty_injectiveRegion`.

`FundamentalTheorem/Injective/EdgeGaugeFamily.lean`:
`exists_edgeGaugeFamily`.

`FundamentalTheorem/Injective/EdgeMiddlePhysical.lean`:
`EdgeBlockedThreeSiteInjective`, `EdgeMiddleBoundaryLabel`, `EdgeMiddlePhysicalConfig`,
`EdgeMiddleTensorInjective`, `IsVertexInjective.edgeBlockedThreeSiteInjective`,
`IsVertexInjective.edgeBlockedThreeSiteInjective_of_middle`, `edgeMiddlePhysicalConfigOf`,
`edgeMiddleRegionBoundaryConfig`, `edgeMiddleRegionBoundaryConfig_eq_iff`,
`edgeMiddleRegionBoundaryConfig_injective`, `edgeMiddleTensorFamily`,
`edgeMiddleTensorInjective_of_isVertexInjective`, `edgeOpenMiddleWeightOn`, `edgeOpenMiddleWeight_eq_on`,
`eq_of_incident_both`, `incident_right_of_isRegionBoundaryEdge_edgeMiddleVertices`,
`isRegionBoundaryEdge_edgeMiddleVertices_of_incident`, `ne_of_isRegionBoundaryEdge_edgeMiddleVertices`,
`regionBlockedWeight_edgeMiddleRegionBoundaryConfig`.

`FundamentalTheorem/Injective/FundamentalTheorem.lean`:
`exists_stateCoeff_ne_zero`, `fundamentalTheorem_PEPS_of_bondDim`, `gaugeConsistency`,
`nonempty_incidentEdge_of_connected`, `prod_perVertexScalar_eq_one`, `stateCoeff_eq_vertexComplement`.

`FundamentalTheorem/Injective/GaugeAction.lean`:
`absorbEdgeGauges`, `absorbEdgeGauges_bondDim`, `absorbEdgeGauges_component`,
`edgeInsertedCoeff_eq_sum_complement`, `edge_gauge_absorption`, `insertedOpenConfigEquiv`.

`FundamentalTheorem/Injective/GaugeConsistencyConnectivityCounterexample.lean`:
`GaugeConsistencyConnectivityCounterexample.GaugeConsistencyConclusion`,
`GaugeConsistencyConnectivityCounterexample.GaugeConsistencyStatement`,
`GaugeConsistencyConnectivityCounterexample.gaugeConsistencyStatement_false`,
`GaugeConsistencyConnectivityCounterexample.not_gaugeConsistencyConclusion`.

`FundamentalTheorem/Injective/InsertionAlgebra.lean`:
`IsEdgeBlockedInsertionAlgebraIsomorphism`, `PostAbsorptionEdgeInsertionEquality`,
`edgeIncidentReferenceResidual`, `edgeInsertedCoeff_injective`, `edgeOpenMiddleWeight_update_left`,
`edgeOpenMiddleWeight_update_right`, `edgeRealizationSum_left_eq_sum_edgeBlockedCoeff`,
`edgeRealizationSum_left_sameState`, `edgeRealizationSum_right_eq_sum_edgeBlockedCoeff`,
`edgeRealizationSum_right_sameState`, `edgeRightInsertionOp`, `edgeRightInsertionOp_add`,
`edgeRightInsertionOp_mul`, `edgeRightInsertionOp_realizes`,
`edgeRightInsertionOp_realizes_edgeTransferMatrix`, `edgeRightInsertionOp_smul`, `edgeTransferAlgEquiv`,
`edgeTransferAlgHom`, `edgeTransferAlgHom_apply`, `edgeTransferAlgHom_comp_self`, `edgeTransferLinearMap`,
`edgeTransferMatrix`, `edgeTransferMatrix_add`, `edgeTransferMatrix_edgeInsertedCoeff`,
`edgeTransferMatrix_mul`, `edgeTransferMatrix_one`, `edgeTransferMatrix_smul`,
`edge_matrix_unique_of_realizes`, `exists_edgeInsertedCoeff_eq`, `isEdgeBlockedInsertionAlgebraIsomorphism`.

`FundamentalTheorem/Injective/InsertionCoefficientRealization.lean`:
`edgeInsertedCoeff_endpointPhysicalRealization`, `edgeInsertedCoeff_eq_sum_left_physicalRealization`,
`edgeInsertedCoeff_eq_sum_right_physicalRealization`.

`FundamentalTheorem/Injective/InsertionRealization.lean`:
`EdgeBlockedThreeSiteInjective.endpoint_linearIndependent`, `edgeMergeConfig`, `edgeMergeConfig_left`,
`edgeMergeConfig_middle`, `edgeMergeConfig_right`, `edgeMiddleTensorMap`,
`edgeMiddleTensorMap_injective_of_injective`, `edgeOpenMiddleWeight_merge`,
`edgeVirtualInsertionPhysicalRealization`, `physical_to_virtual_insertion`,
`resonate_endpoint_coeff_reconcile`, `resonate_invert_left_endpoint`, `resonate_invert_right_endpoint`,
`resonate_middle_inverted`, `sum_edgeBoundary_eq_edgeMiddleTensorMap`.

`FundamentalTheorem/Injective/LocalGaugeExtraction.lean`:
`isVertexInjective_absorbEdgeGauges`, `perVertexScalar`, `piProductKernel_isUnit`, `piProductKernel_mul`,
`post_absorption_edge_insertion_equality`.

`FundamentalTheorem/Injective/OneVertexComparison.lean`:
`assembleσ`, `assembleσ_of_ne`, `assembleσ_self`, `complementTwoBlock`, `complementTwoBlock_apply`,
`constrained_mu_sum_collapse`, `edgeInsertedCoeff_eq_doubled`, `edgeInsertedCoeff_eq_twoBlock_left`,
`edgeInsertedCoeff_eq_twoBlock_right`, `isTwoBlockInjective_complementTwoBlock`,
`isTwoBlockInjective_vertexTwoBlock`, `localOfDoubled_eq_global_off_left`,
`localOfDoubled_eq_global_off_right`, `localOfDoubled_eq_update_at_left`, `localOfDoubled_eq_update_at_right`,
`orientedInsert`, `prod_split_off_vertex`, `sameAwayFromBond_iff_update`,
`sameTwoBlockInsertions_of_edgeInsertedCoeff_eq`, `twoBlockInsertedCoeff_eq_edgeInsertedCoeff`,
`twoBlockInsertedCoeff_vertex_complement`, `twoBlock_lhs_collapsed`, `twoBlock_lhs_global`, `vertexTwoBlock`,
`vertexTwoBlock_apply`, `virtualConfigSplitAt`, `virtualConfigSplitAt_symm_edge`,
`virtualConfigSplitAt_symm_ne`.

`FundamentalTheorem/Injective/TwoInjectiveComparison.lean`:
`one_vertex_complement_comparison`.

`FundamentalTheorem/Normal/BlockingDataEdgeGauge.lean`:
`coherentFrameOfBlockingData`, `coherentFrameOfBlockingData_blue`, `coherentFrameOfBlockingData_complement`,
`coherentFrameOfBlockingData_isPartition`, `coherentFrameOfBlockingData_red`.

`FundamentalTheorem/Normal/CoarseThreeSite/CoarseThreeSite.lean`:
`CoarseBlockingFrame`, `CoarseBlockingFrame.coarseTensor`, `CoarseBlockingFrame.coarseTensor_component`,
`CoarseBlockingFrame.coarseTensor_component_eq`,
`CoarseBlockingFrame.coarseTensor_edgeBlockedThreeSiteInjective`,
`CoarseBlockingFrame.coarseTensor_isVertexInjective`, `CoarseBlockingFrame.legEquiv`,
`CoarseBlockingFrame.regionOf`, `CoarseBlockingFrame.regionOf_injective`, `coarseDecode`, `coarseDecodeEquiv`,
`coarseDecode_surjective`, `coarseDim`, `coarseEdgeBC`, `coarseEdgeRB`, `coarseEdgeRC`, `coarseGraph`,
`coarseProj`, `coarseProj_surjective`, `coarse_exists_edgeInsertedCoeff_eq`.

`FundamentalTheorem/Normal/CoarseThreeSite/CoherentFrame.lean`:
`CoarseBlockingFrame.IsPartition`, `CoarseBlockingFrame.IsPartition.mem_complement_iff`,
`CoarseBlockingFrame.IsPartition.mem_complement_of_notMem`, `CoarseBlockingFrame.IsPartition.sdiff_red`,
`CoarseBlockingFrame.coarseTensor_component_blue`, `CoarseBlockingFrame.coarseTensor_component_complement`,
`CoarseBlockingFrame.coarseTensor_component_red`, `CoarseBlockingFrame.edgeRegions`,
`CoarseBlockingFrame.isCrossingEdge_red_blue_or_blue_complement`,
`CoarseBlockingFrame.isCrossingEdge_red_blue_or_red_complement`,
`CoarseBlockingFrame.isCrossingEdge_red_complement_or_blue_complement`,
`CoarseBlockingFrame.stateCoeff_coarseTensor_eq_threeRegionSum`, `CoarseBlockingFrame.toThreeBlockGeometry`,
`CoherentCoarseBlockingFrame`, `CoherentCoarseBlockingFrame.frame`,
`CoherentCoarseBlockingFrame.legEquivBlue_apply_eq`,
`CoherentCoarseBlockingFrame.legEquivBlue_eq_bondModel_bc`,
`CoherentCoarseBlockingFrame.legEquivBlue_eq_bondModel_rb`,
`CoherentCoarseBlockingFrame.legEquivComplement_apply_eq`,
`CoherentCoarseBlockingFrame.legEquivComplement_eq_bondModel_bc`,
`CoherentCoarseBlockingFrame.legEquivComplement_eq_bondModel_rc`,
`CoherentCoarseBlockingFrame.legEquivRed_apply_eq`, `CoherentCoarseBlockingFrame.legEquivRed_eq_bondModel_rb`,
`CoherentCoarseBlockingFrame.legEquivRed_eq_bondModel_rc`, `CrossingConfig`, `IsCrossingEdge.boundary_left`,
`IsCrossingEdge.not_incident`, `IsCrossingEdge.of_incident`, `IsCrossingEdge.symm`, `incidentBC1`,
`incidentBC2`, `incidentRB0`, `incidentRB1`, `incidentRC0`, `incidentRC2`.

`FundamentalTheorem/Normal/CoarseThreeSite/FiberCollapse.lean`:
`TripleAgrees`, `bondModel_bc_eq_of_legEquivBlue_eq`, `bondModel_bc_eq_of_legEquivComplement_eq`,
`bondModel_rb_eq_of_legEquivBlue_eq`, `bondModel_rb_eq_of_legEquivRed_eq`,
`bondModel_rc_eq_of_legEquivComplement_eq`, `bondModel_rc_eq_of_legEquivRed_eq`,
`coarseConfig_constraint_set`, `coarse_edge_cases`, `coarse_virtualConfig_ext`, `crossingLabel`,
`crossingLabel_apply`, `crossingTripleEquiv`, `crossingTripleEquiv_apply`, `legEquivBlue_eq_of_bondModel`,
`legEquivComplement_eq_of_bondModel`, `legEquivRed_eq_of_bondModel`, `not_crossing_of_crossing_disjoint`,
`perEta_threeRegionProduct_eq`, `threeRegionSum_eq_agreeingTripleSum`, `tripleToEta`, `tripleToEta_bc`,
`tripleToEta_rb`, `tripleToEta_rc`.

`FundamentalTheorem/Normal/CoarseThreeSite/InsertedCoefficientDescent.lean`:
`CrossTripleAgreesAwayRB`, `SameAwayFromRBBundle`, `redBoundaryRBCrossing`, `redBoundaryRBCrossing_apply`,
`redBundleInsertedCoeff`, `redBundleInsertedCoeff_eq`.

`FundamentalTheorem/Normal/CoarseThreeSite/InsertedCoefficientDescentBundle.lean`:
`blueRBIndex`, `bondModelMatrix`, `bondModelMatrix_apply`, `bondModelMatrix_bondModel`,
`bondModel_blueRBIndex`, `edgeInsertedCoeff_coarseTensor_eq_threeRegionSum`, `edgeInsertedCoeff_eq_pairSum`,
`edgeRightLocalConfig_override`, `legEquivBlue_overrideEdge_apply`,
`legEquivBlue_overrideEdge_eq_of_bondModel`, `legEquivBlue_override_pairToEtaY`,
`legEquivComplement_pairToEtaY`, `legEquivRed_pairToEtaY`, `mCoupledThreeRegionSum_eq_relaxedTripleSum`,
`overrideEdge`, `overrideEdge_edge`, `overrideEdge_ne`, `pairConfig_constraint_set`, `pairToEtaY`,
`perPair_threeRegionProduct_eq`.

`FundamentalTheorem/Normal/CoarseThreeSite/RelaxedTripleMerge.lean`:
`HostFreeLegs`, `HostPairAgrees`, `RedHostAgrees`, `blueProd_hostMerge`, `complProd_hostMerge`,
`crossTripleAgreesAwayRB_iff`, `crossingLabel_eq_redBoundaryRBCrossing`, `hostBlueFreeBondProd`,
`hostFiberLegs`, `hostFiberPair`, `hostFreeLegs_card`, `hostMerge`, `hostMergeFiberProd`,
`hostMergeFiber_card`, `hostMerge_complement`, `hostMerge_fiberwise_collapse`, `hostMerge_not_complement`,
`hostProd_hostMerge_eq`, `isRegionIncidentEdge_complement_of_crossing_bc`,
`isRegionIncidentEdge_complement_of_crossing_rc`, `not_isRegionIncidentEdge_complement_of_crossing_rb`,
`redBoundaryRBCrossing_hostMerge`, `relaxedTripleSum_mergedSummand_eq`, `relaxedTriple_summand_eq`,
`sameAwayFromRBBundle_regionBoundaryLabel_iff`.

`FundamentalTheorem/Normal/CoarseThreeSite/RelaxedTripleMergeAssembly.lean`:
`edgeInsertedCoeff_coarseTensor_descent`, `redBundleInsertedCoeff_bondModelMatrix_eq_configSum`,
`relaxedTripleSum_collapse`.

`FundamentalTheorem/Normal/CoarseThreeSite/SingleCrossingDescent.lean`:
`crossingEdge_unique`, `isRegionBoundaryEdge_singleCrossing`, `redBundleInsertedCoeff_singleton`,
`sameAwayFromRBBundle_iff_sameAwayFromBond`, `singleCrossing`, `singletonBundleMatrix`,
`singletonCrossingEquiv`, `singletonCrossingEquiv_apply`, `singletonCrossingEquiv_redBoundaryRBCrossing`.

`FundamentalTheorem/Normal/CoarseThreeSite/SingleEdgeTransfer.lean`:
`bondModelMatrix_eq_singletonBundleMatrix`, `bridgeEquiv`, `coeffTransferMap_eq_regionEdgeTransfer`,
`edgeInsertedCoeff_coarseTensor_descent_single`, `exists_descent_legs`,
`exists_regionEdgeGauge_of_coherentFrames`, `exists_regionInsertedCoeff_eq_of_coherentFrames`,
`exists_regionInsertedCoeff_eq_sharedRegion`, `exists_regionInsertedCoeff_eq_sharedRegion_symm`,
`hostMergeFiberProd_eq`, `hostMergeFiberProd_pos`, `hsingle_transport`, `regionEdgeTransfer`,
`regionEdgeTransfer_mul`, `regionEdgeTransfer_regionInsertedCoeff`,
`regionEdgeTransfer_regionInsertedCoeff_sharedRegion`, `regionInjective_compl_red`,
`regionInsertedCoeff_congr`, `regionInsertedCoeff_eq_of_coarse_eq`.

`FundamentalTheorem/Normal/CoarseThreeSite/ThreeRegionMerge.lean`:
`FreeLegs`, `TripleAgrees.bc`, `TripleAgrees.rb`, `TripleAgrees.rc`, `agreeingTripleSum_collapse`,
`agreeing_summand_eq`, `assembleTri`, `assembleTri_blue`, `assembleTri_compl`, `assembleTri_eq_decode`,
`assembleTri_red`, `blueProd_triMerge`, `coarseTensor_sameState_of_sameState`,
`complIncident_of_not_red_not_blue`, `complProd_triMerge`, `freeLegs_card`, `isCrossing_bc_of_incident`,
`isCrossing_rb_of_incident`, `isCrossing_rc_of_incident`, `not_isRegionIncidentEdge_blue_of_crossing_rc`,
`prod_assembleTri_split`, `redProd_triMerge`, `regionNonIncidentBondProd`, `stateCoeff_coarseTensor_collapse`,
`sum_triMergedSummand`, `triFiberLegs`, `triFiberTriple`, `triFiber_card`, `triMerge`, `triMergedSummand`.

`FundamentalTheorem/Normal/CoherentFrameInstance.lean`:
`blueBoundaryEquivOf`, `bondModelOf`, `coarseBondDimOf`, `coarseBondDimOf_pos`, `coarseFrameOfRegions`,
`coarseFrameOfRegions_factor_blue_bc`, `coarseFrameOfRegions_factor_blue_rb`,
`coarseFrameOfRegions_factor_compl_bc`, `coarseFrameOfRegions_factor_compl_rc`,
`coarseFrameOfRegions_factor_red`, `coarseFrameOfRegions_factor_red_rc`, `coherentBondModel`,
`coherentBondModel_bc`, `coherentBondModel_rb`, `coherentBondModel_rc`, `coherentFrameOfRegions`,
`complementBoundaryEquivOf`, `crossing_red_blue_or_blue_complement`, `crossing_red_blue_or_red_complement`,
`crossing_red_complement_or_blue_complement`, `incident0_cases`, `incident1_cases`, `incident2_cases`,
`legPair0`, `legPair1`, `legPair2`, `not_crossing_red_blue_blue_complement`,
`not_crossing_red_blue_red_complement`, `not_crossing_red_complement_blue_complement`,
`partner_mem_of_crossing`, `redBoundaryEquivOf`.

`FundamentalTheorem/Normal/NormalBondDimension.lean`:
`IsVertexInjective.scaleVertex`, `bondDim_apply_eq_of_coherentFrames`, `regionNonIncidentBondProd_pos`,
`scaleVertex`, `stateCoeff_scaleVertex`.

`FundamentalTheorem/Normal/NormalSquareEdgeCoeff.lean`:
`exists_absorbingGauge_normalSquareHorizontalTranslatedEdge`,
`exists_absorbingGauge_normalSquareVerticalTranslatedEdge`,
`exists_absorbingGauge_of_normalSquareInteriorEdgeDatum`, `exists_normalSquareInteriorAbsorbedGaugeFamily`,
`exists_regionEdgeGauge_normalSquareHorizontalTranslatedEdge_coeff`,
`exists_regionEdgeGauge_normalSquareVerticalTranslatedEdge_coeff`.

`FundamentalTheorem/Normal/NormalSquareUnconditionalFundamentalTheorem.lean`:
`comparisonRegionProportional_of_interiorAbsorbed`, `comparisonSquareProportional_of_interiorAbsorbed`,
`exists_windowScalar_of_interiorAbsorbed`.

`FundamentalTheorem/Torus/TorusEdgeGaugeCovariance.lean`:
`gaugeConj_eq_of_coeffIdentities_target`.

`FundamentalTheorem/Torus/TorusGaugeUniqueness.lean`:
`edgeInsertedCoeff_eq_pow_card_mul_reindexTensor`, `torusAbsorbedGauge_unique_scalar_of_region`.

`FundamentalTheorem/Torus/Window/EndOperation.lean`:
`existsUnique_virtualOperation_of_horizontalStaircaseEndPair`,
`horizontalStaircaseLeftWindow_extendInsert_eq_singleBondContraction`,
`horizontalStaircaseRightWindow_extendInsert_eq_singleBondContraction`,
`singleBondContraction_eq_of_horizontalStaircaseEndPair_extendInsert_eq`.

`FundamentalTheorem/Torus/Window/EndPairBoundary.lean`:
`HorizontalStaircaseLeftExternalBoundaryConfig`, `HorizontalStaircaseLeftExternalBoundaryEdge`,
`HorizontalStaircaseRightExternalBoundaryConfig`, `HorizontalStaircaseRightExternalBoundaryEdge`,
`eq_referenceEdge_of_isRegionBoundaryEdge_both_endWindows`, `isRegionBoundaryEdge_window_of_endPair`,
`ne_referenceEdge_of_isRegionBoundaryEdge_endPair`, `horizontalStaircaseEndPairBoundaryConfigEquiv`,
`horizontalStaircaseEndPairBoundaryConfigEquiv_fst`, `horizontalStaircaseEndPairBoundaryConfigEquiv_snd`,
`horizontalStaircaseEndPair_sdiff_leftWindow`, `horizontalStaircaseEndPair_sdiff_rightWindow`,
`horizontalStaircaseLeftAwayConfigEquiv`, `horizontalStaircaseLeftExternalBoundaryEdgeEquiv`,
`horizontalStaircaseLeftWindowBoundaryConfigEquiv`, `horizontalStaircaseLeftWindowBoundaryConfigEquiv_fst`,
`horizontalStaircaseLeftWindowBoundaryConfigEquiv_snd`,
`horizontalStaircaseNotLeftExternalBoundaryConfigEquiv`,
`horizontalStaircaseNotLeftExternalBoundaryEdgeEquiv`, `horizontalStaircaseRightAwayConfigEquiv`,
`horizontalStaircaseRightExternalBoundaryEdgeEquiv`, `horizontalStaircaseRightWindowBoundaryConfigEquiv`,
`horizontalStaircaseRightWindowBoundaryConfigEquiv_fst`,
`horizontalStaircaseRightWindowBoundaryConfigEquiv_snd`.

`FundamentalTheorem/Torus/Window/EndPairCrossing.lean`:
`isRegionBoundaryEdge_endPair_of_leftWindow`, `isRegionBoundaryEdge_endPair_of_rightWindow`,
`isRegionBoundaryEdge_horizontalStaircaseRightWindow_referenceEdge`,
`not_isRegionBoundaryEdge_horizontalStaircaseEndPair_referenceEdge`.

`FundamentalTheorem/Torus/Window/EndWindowCoupling.lean`:
`horizontalStaircaseEndWindows_externalCrossingBondProd_eq`,
`horizontalStaircaseLeftWindow_isExternalCrossingEdge_iff`,
`horizontalStaircaseLeftWindow_normalized_threeBlockBlueCoeff_factorization`,
`horizontalStaircaseLeftWindow_threeBlockBlueCoeff_eq_zero_of_external_ne`,
`horizontalStaircaseLeftWindow_threeBlockBlueCoeff_factorization`,
`horizontalStaircaseRightWindow_isExternalCrossingEdge_iff`,
`horizontalStaircaseRightWindow_normalized_threeBlockBlueCoeff_factorization`,
`horizontalStaircaseRightWindow_threeBlockBlueCoeff_eq_zero_of_external_ne`,
`horizontalStaircaseRightWindow_threeBlockBlueCoeff_factorization`.

`Injectivity/Region/VertexComplementInjective.lean`:
`isRegionBoundaryEdge_vertexComplementVertices_iff`, `regionBlockedWeight_vertexComplement`,
`vertexComplementBoundaryConfigEquiv`, `vertexComplementBoundaryConfigEquiv_regionBoundaryLabel`,
`vertexComplementBoundaryEdgeEquiv`, `vertexComplementPhysicalConfigEquiv`,
`vertexComplementTensorInjective_of_isVertexInjective`, `vertexComplementVertexEquiv`.

`Tensor/Network/Blocking.lean`:
`EdgeBoundaryConfig`, `EdgeDiagonalInsertedBoundaryConfig`, `EdgeInsertedBoundaryConfig`, `EdgeMiddleConfig`,
`EdgeOpenMiddleConfig`, `SameState.edgeBlockedCoeff_eq`, `edgeBlockedCoeff`, `edgeBlockedCoeff_eq_stateCoeff`,
`edgeBoundaryConfigEquivDiagonalInsertedBoundaryConfig`, `edgeBoundaryConfigEquivProd`,
`edgeBoundaryLeftIndexEquivInsertedBoundaryConfig`, `edgeBoundaryMatches`, `edgeBoundaryOfVirtualConfig`,
`edgeBoundaryOfVirtualConfig_matches`, `edgeBoundaryRightIndexEquivInsertedBoundaryConfig`,
`edgeBoundaryToInsertedBoundaryConfig`, `edgeComplementValue`, `edgeInsertedBoundaryConfigEquivProd`,
`edgeInsertedCoeff_identity_diagonal_summand`, `edgeInsertedCoeff_identity_offDiagonal_summand`,
`edgeInsertedLeftLocalConfig`, `edgeInsertedLeftLocalConfig_edgeBoundaryToInsertedBoundaryConfig`,
`edgeInsertedLeftLocalConfig_edgeBoundary_rightIndex`, `edgeInsertedLeftLocalConfig_edgeIndex`,
`edgeInsertedLeftLocalConfig_residual`, `edgeInsertedRightLocalConfig`,
`edgeInsertedRightLocalConfig_edgeBoundaryToInsertedBoundaryConfig`,
`edgeInsertedRightLocalConfig_edgeBoundary_leftIndex`, `edgeInsertedRightLocalConfig_edgeIndex`,
`edgeInsertedRightLocalConfig_residual`, `edgeLeftLocalConfig`, `edgeLeftLocalConfig_edgeIndex`,
`edgeLeftLocalConfig_eq_of_boundaryMatches`, `edgeLeftLocalConfig_residual`, `edgeLeftVertices`,
`edgeMiddleConfigEquivOpenMiddleConfig`, `edgeMiddleConfigToOpenMiddleConfig`, `edgeMiddleVertices`,
`edgeMiddleWeight`, `edgeMiddleWeight_eq_edgeOpenMiddleWeight`, `edgeOpenBoundaryMatches`,
`edgeOpenMiddleConfigToMiddleConfig`, `edgeOpenMiddleConfigToMiddleConfig_apply_ne`, `edgeOpenMiddleWeight`,
`edgeRightLocalConfig`, `edgeRightLocalConfig_edgeIndex`, `edgeRightLocalConfig_eq_of_boundaryMatches`,
`edgeRightLocalConfig_residual`, `edge_ne_of_middle_incident`, `instFintypeEdgeBoundaryConfig`,
`instFintypeEdgeComplementConfig`, `instFintypeEdgeDiagonalInsertedBoundaryConfig`,
`instFintypeEdgeInsertedBoundaryConfig`, `instFintypeEdgeMiddleConfig`, `instFintypeEdgeOpenMiddleConfig`,
`mem_edgeLeftVertices`, `mem_edgeMiddleVertices_iff`, `otherLeft_edge_ne`, `otherRight_edge_ne`,
`prod_univ_splitAtEdge`, `stateCoeff_splitAtEdge`, `virtualConfigEquivEdgeBoundary`.

`Tensor/Network/IdentityInsertion.lean`:
`SameState.edgeInsertedCoeff_identity_eq`, `edgeInsertedCoeff_identity`,
`edgeInsertedCoeff_identity_eq_stateCoeff`.

`Tensor/Network/VirtualInsertion.lean`:
`LocalVirtualOp`, `OtherIncidentEdge`, `ResidualLocalConfig`, `incidentMatrixOfLocalOp`,
`incidentMatrixOfLocalOp_localIncidentMatrixOp`, `instFintypeOtherIncidentEdge`,
`instFintypeResidualLocalConfig`, `localIncidentMatrixOp`, `localIncidentMatrixOp_add`,
`localIncidentMatrixOp_apply`, `localIncidentMatrixOp_comp`, `localIncidentMatrixOp_physicalRealizationAt`,
`localIncidentMatrixOp_single`, `localIncidentMatrixOp_smul`, `localProjectorAt`,
`localProjectorAt_apply_localTensorMap`, `localTensorMap_localIncidentMatrixOp_single`,
`localVirtualConfigSplitAt`, `localVirtualConfigSplitAt_apply_fst`, `localVirtualConfigSplitAt_apply_snd`,
`localVirtualConfigSplitAt_symm_apply_fst`, `localVirtualConfigSplitAt_symm_apply_snd`,
`localVirtualOpOfPhysicalOpAt`, `localVirtualOpOfPhysicalOpAt_eq_of_realizes`,
`localVirtualOpOfPhysicalOpAt_spec`, `physRealizeLocalOpAt`, `physRealizeLocalOpAt_add`,
`physRealizeLocalOpAt_comp`, `physRealizeLocalOpAt_smul`, `physRealizeLocalOpAt_spec`.

`Tensor/Region/VertexComplement.lean`:
`VertexComplementPhysicalConfig`, `VertexComplementTensorInjective`, `mem_vertexComplementVertices_iff`,
`vertexComplementTensorFamily`, `vertexComplementVertices`, `vertexComplementWeight`, `vertexStarLabel`,
`vertexStarLabel_apply`.
