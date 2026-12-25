# Audit: one route to the two-dimensional area law and to the PEPS approximation

**Date:** 2026-12-24
**Scope:** `TNLean/PEPS/AreaLaw/`, `TNLean/PEPS/Approximation/` and the blueprint chapters that present them

## Finding

The final theorems, `uniformAreaLaw` and `polynomialPEPSApproximation`, are proved through
statements whose constants and thresholds are named by explicit formulas
(`..._of_threshold_le`, `..._explicit`, `..._of_le`). Beside this route the library kept an older one:

- existential or eventual versions of the same statements (`exists_...`, `eventually_...`);
- versions for the transport constants chosen by an existence theorem, beside the versions for any
  constants satisfying `FiniteFamilyTransportBound`;
- a compactness argument for the footprint ratios of the dyadic guides, superseded by the
  explicit ratios `pointTreatmentRatio` and `directRepaintingRatio`;
- a separate hole encoder with its tag register, superseded by the encoder of a square patch
  (`SquarePatch.encoder`), which uses only the orthonormal bases;
- intermediate reductions and side lemmas that no theorem used.

None of these is used in the proof of either theorem.

## Change

370 declarations were deleted. Each printed numbered result of the two manuscripts keeps
one Lean statement, the explicit one, and declarations proving a clause of a printed result were
kept even when no later proof uses them. Where the blueprint states that a constant or threshold
exists, the entry now cites the explicit theorem; the chapter "The two-dimensional area law and
approximation by PEPS" says so once. Blueprint entries that stated only a deleted auxiliary result were removed,
and entries that stated the same theorem twice, once with existential and once with explicit
constants, were merged. No hypothesis was added to a surviving declaration, and no statement was weakened.

## Statements superseded by an explicit one

| File in `TNLean/PEPS/` | Removed → kept |
|------|---------|
| `Approximation/Cells/AngularResetWidth.lean` | `exists_angular_reset_width_bound_of_slope` → `angular_reset_width_bound_of_threshold_le`; `exists_angular_reset_width_lt_of_slope` → `angular_reset_width_lt_of_threshold_le`; `exists_reset_scale_polylog_le` → `reset_scale_polylog_le_of_resetPolylogScale_le` |
| `Approximation/Cells/CellPartitionCount.lean` | `exists_cell_generation_count_bound` → `cell_generation_count_bound` |
| `Approximation/Cells/CellTwoFamilyPartition.lean` | `CellPartition.exists_cell_twoFamily_partition` → `cell_twoFamily_partition` |
| `Approximation/DoubledHamiltonian/ResetUnitary.lean` | `SquareInteraction.exists_reset_localized_filter` → `reset_localized_filter`; `SquareInteraction.exists_reset_unitary` → `reset_unitary` |
| `Approximation/DoubledHamiltonian/SupportedPhysicalBufferGaussian.lean` | `SquareInteraction.exists_supported_buffer_gaussian_integral` → `supported_buffer_gaussian_integral` |
| `Approximation/FrameChanges/GuideFrameRewriteCircuit.lean` | `PlaneConditions.exists_originalCircuit` → `exists_originalCircuit_isSourceBounded` |
| `Approximation/Guides/DyadicProtocolConstants.lean` | `IsProtocolConstants.eventually_protocolSeparations` → `protocolSeparations` |
| `Approximation/Guides/DyadicReadingFootprints.lean` | `exists_template_footprintRatio_reading` → `template_footprintRatio_reading_of_le` |
| `Approximation/Information/AngularInformationFromGap.lean` | `exists_isAngularScale_ge` → `exists_isAngularScale` |
| `Approximation/Information/AngularResetWidthFromCellInformation.lean` | `exists_angular_reset_width_lt_of_cell_information` → `angular_reset_width_lt_of_cell_information` |
| `Approximation/Information/CellConditionalInformation.lean` | `exists_cell_conditionalMutualInformation_le_of_sublinearCollarBound` → `cell_conditionalMutualInformation_le_of_sublinearCollarBoundAt` |
| `Approximation/NestedPatches/NestedPatchApproximation.lean` | `SquareEntropyAreaLaw.exists_uniform_nestedPatch_cylinders` → `uniform_nestedPatch_cylinders` |
| `Approximation/NestedPatches/NestedPatchEnergy.lean` | `exists_uniform_nestedPatch_minimizer_marginal_closeness` → `nestedPatch_minimizer_marginal_closeness` |
| `Approximation/NestedPatches/RangeNestedPatchEnergy.lean` | `exists_uniform_rangeNestedPatch_minimizer_marginal_closeness` → `rangeNestedPatch_minimizer_marginal_closeness` |
| `Approximation/PatchRewrite/PatchRewriteCircuit.lean` | `WeightedGate.exists_originalCircuit` → `exists_originalCircuit_isSourceBounded`; `SmallPatchRewrite.exists_originalCircuit_refVec` → `exists_originalCircuit_refVec_isSourceBounded` |
| `Approximation/Protocol/DyadicLevelEvents.lean` | `exists_resize_hasSourceBoundedChange` → `resize_hasSourceBoundedChange_of_le` |
| `Approximation/Protocol/DyadicProtocolFinalReadout.lean` | `DyadicProtocol.exists_reference_changes_unitLevel` → `exists_reference_changes_of_readoutCircuit` |
| `Approximation/Protocol/DyadicProtocolFromEvents.lean` | `exists_isDistributionProtocol_of_largeRepaintings` → `exists_isDistributionProtocol_of_largeRepaintings_of_le` |
| `Approximation/Protocol/DyadicTreatedFrames.lean` | `exists_pointTreatment_hasSourceBoundedChange` → `pointTreatment_hasSourceBoundedChange_of_le` |
| `Approximation/Routing/PartyColumnRouting.lean` | `exists_squarePEPS_of_product_reference_dyadicRouting` → `exists_squarePEPS_of_fixInput_dyadicRouting` |
| `AreaLaw/AmplificationCutClearance.lean` | `exists_threshold_graphNeighborhood_collar_subset` → `graphNeighborhood_collar_subset_of_threshold_le` |
| `AreaLaw/BirthRegions/BirthTemplates/BirthSeparationAtoms.lean` | `exists_beltAtom_dichotomy` → `beltAtom_dichotomy` |
| `AreaLaw/BirthRegions/BirthTemplates/BirthSeparationInitial.lean` | `exists_birthSeparation_of_uniformRepairInductionStatement` → `exists_threshold_birthSeparation_of_uniformRepairInductionStatement`; `exists_initialBeltRun_birth_separation` → `initialBeltRun_birth_separation` |
| `AreaLaw/BirthRegions/BirthTemplates/BirthSeparationRepair.lean` | `exists_isRepairBirthSeparated_of_isUniformRepairInduction` → `isRepairBirthSeparated_of_isUniformRepairInduction`; `exists_isRepairBirthSeparated_of_uniformRepairInductionStatement` → `exists_threshold_isRepairBirthSeparated_of_uniformRepairInductionStatement` |
| `AreaLaw/BirthRegions/BirthTemplates/BirthSeparationReplacement.lean` | `exists_repairSameLabel_dichotomy` → `repairSameLabel_dichotomy` |
| `AreaLaw/BirthRegions/BirthTemplates/DescendantCutClearance.lean` | `eventually_descendant_cutClearance_scales` → `descendant_cutClearance_scales_of_le` |
| `AreaLaw/BirthRegions/BirthTemplates/PrimaryBirthTemplates.lean` | `exists_primaryScannerConstant` → `primaryScannerConstant_spec` |
| `AreaLaw/BirthRegions/BirthTemplates/RepairActualBirthTemplates.lean` | `exists_uniform_repairStage_birth_templates` → `repairStage_birth_templates_of_le` |
| `AreaLaw/BirthRegions/FinalRegions/RepairNonprimaryRetainedCount.lean` | `exists_uniform_repairStage_positive_rank_prefix_bound` → `repairStage_positive_rank_prefix_le`; `exists_uniform_repairStage_retained_positive_rank_bound` → `repairStage_retained_positive_rank_le` |
| `AreaLaw/BirthRegions/FinalRegions/RepairRetainedNonprimaryErrorSum.lean` | `exists_uniform_repairStage_retained_positive_rank_error_sum_bound` → `repairStage_retained_positive_rank_error_sum_le` |
| `AreaLaw/BirthRegions/FinalRegions/RepairTotalMarkPrefixCount.lean` | `exists_repairMarkAncestor_prefix_layer_bound` → `repairMarkAncestor_prefix_layer_le`; `exists_uniform_repairStage_markIndex_prefix_bound` → `repairStage_markIndex_prefix_le` |
| `AreaLaw/BirthRegions/FinalRegions/TwoFamilyAssembly.lean` | `exists_uniform_repairStage_primary_error_sum_bound` → `repairStage_primary_error_sum_le` |
| `AreaLaw/BirthRegions/Layers/BeltMarks.lean` | `exists_sparse_dyadic_belt_marks_shift` → `exists_sparse_dyadic_belt_shift` |
| `AreaLaw/BirthRegions/Layers/InitialPrimaryErrorSum.lean` | `exists_uniform_primaryPitchIndices_error_sum_bound` → `primaryPitchIndices_error_sum_le` |
| `AreaLaw/BirthRegions/Layers/ScaleSeparation.lean` | `exists_dyadicScale_side_ratios` → `dyadicScale_side_ratios` |
| `AreaLaw/BirthRegions/RepairStages/InitialBeltCount.lean` | `exists_uniform_initial_belt_card_bound` → `initial_belt_card_le` |
| `AreaLaw/BirthRegions/RepairStages/RepairBirthRank.lean` | `exists_uniform_repairStage_positive_rank_length_lower_bound` → `repairStage_positive_rank_length_lower_bound` |
| `AreaLaw/BirthRegions/RepairStages/RepairDepth.lean` | `eventually_fine_clearance` → `fine_clearance_of_fineClearanceThreshold_le` |
| `AreaLaw/BirthRegions/RepairStages/RepairStage.lean` | `exists_uniform_initialRepairStage_weighted_sum_bound` → `initialRepairStage_weighted_sum_le` |
| `AreaLaw/BirthRegions/RepairStages/SimultaneousRepair.lean` | `eventually_repairHalfSide_le` → `repairHalfSide_le_of_repairMarginThreshold_le` |
| `AreaLaw/Collar/Scales/BandCountGrowth.lean` | `eventually_le_K` → `le_K_of_bandCountThreshold_le` |
| `AreaLaw/Collar/Scales/Budgets.lean` | `eventually_continuityCost_le` → `continuityCost_le_of_continuityCostThreshold_le`; `eventually_continuityCost_le_of_fixed_coefficient` → `continuityCost_le_of_fixed_coefficient_of_threshold_le` |
| `AreaLaw/Collar/Scales/FinalScannerAdmissibility.lean` | `exists_finalScanner_admissibility` → `finalScanner_admissibility_of_threshold_le` |
| `AreaLaw/Collar/Scales/FinalSharpErrorPower.lean` | `eventually_finalSharp_powerEnvelope_le` → `finalSharp_powerEnvelope_le_of_finalSharpEnvelopeThreshold_le`; `exists_finalSharp_error_le` → `finalSharp_error_le_of_finalSharpErrorThreshold_le`; `exists_finalSharp_source_error_le` → `finalSharp_source_error_le_of_finalSharpErrorThreshold_le` |
| `AreaLaw/Collar/Scales/FinalSharpScalarBounds.lean` | `eventually_bandCount_le_rpow` → `bandCount_le_rpow_of_scaleFactsThreshold_le`; `exists_finalSharp_scale_bounds` → `finalSharp_scale_bounds_of_finalSharpScaleThreshold_le` |
| `AreaLaw/Collar/Scales/RadiusAsymptotics.lean` | `eventually_const_mul_roundedLogRadius_cube_le_rpow` → `const_mul_roundedLogRadius_pow_le_rpow_of_threshold_le`; `eventually_roundedLogRadius_le_rpow` → `const_mul_roundedLogRadius_pow_le_rpow_of_threshold_le` with `j = 1` |
| `AreaLaw/Collar/Scales/SharpMomentScale.lean` | `eventually_mul_a_sqrt_budget_le` → `mul_a_sqrt_budget_le_of_momentRadiusThreshold_le`; `exists_a_le_moment_radius` → `a_le_moment_radius_of_momentRadiusThreshold_le` |
| `AreaLaw/Collar/Scales/SourceDensityScale.lean` | `eventually_principalDensity_le_rpow` → `principalDensity_le_rpow_of_principalDensityThreshold_le`; `exists_principalDensity_le_rpow` → `principalDensity_le_rpow_of_principalDensityThreshold_le`; `exists_final_principalDensity_le_rpow` → `final_principalDensity_le_rpow_of_finalPrincipalDensityThreshold_le` |
| `AreaLaw/Collar/Scales/SourceSelectedEnergyPower.lean` | `eventually_final_selectedEnergy_le_rpow` → `final_selectedEnergy_le_rpow_of_finalSelectedEnergyThreshold_le`; `exists_final_selectedEnergy_le_rpow` → `final_selectedEnergy_le_rpow_of_finalSelectedEnergyThreshold_le` |
| `AreaLaw/Collar/Scales/StatusScaleSeparation.lean` | `eventually_one_le_source_bandCount` → `one_le_source_bandCount_of_threshold_le`; `eventually_status_scale_separation` → `status_scale_separation_of_threshold_le` |
| `AreaLaw/CollarEntropy/BoxExponent/BootstrapComparisonBudget.lean` | `exists_bootstrap_binEntropy_cost_bound` → `bootstrap_binEntropy_cost_bound_of_scaleFactsThreshold_le`; `exists_bootstrap_comparison_budget_bound` → `bootstrap_comparison_budget_bound_of_threshold_le` |
| `AreaLaw/CollarEntropy/BoxExponent/BootstrapPrincipalEnergyBounds.lean` | `exists_bootstrap_principal_energy_bound` → `bootstrap_principal_energy_bound_of_threshold_le`; `exists_bootstrap_selected_energy_bound` → `bootstrap_selected_energy_bound_of_threshold_le` |
| `AreaLaw/CollarEntropy/BoxExponent/BootstrapReplicaAbsorption.lean` | `exists_bootstrap_comparison_loss_threshold` → `bootstrap_comparison_loss_of_threshold_le` |
| `AreaLaw/CollarEntropy/BoxExponent/BootstrapRoundBound.lean` | `exists_boxEntropy_le_boxError_bounded_rounds` → `boxEntropy_le_boxError_explicit` |
| `AreaLaw/CollarEntropy/BoxExponent/BootstrapTypicalBudget.lean` | `exists_bootstrap_restored_entropy_budget` → `bootstrap_restored_entropy_budget_of_threshold_le` |
| `AreaLaw/CollarEntropy/BoxExponent/ExponentBootstrap.lean` | `exists_uniform_power_bound_of_eventually` → `uniform_power_bound_of_threshold_le` |
| `AreaLaw/CollarEntropy/BoxExponent/PhysicalBoxBootstrap.lean` | `exists_uniform_boxEntropy_improvement` → `uniform_boxEntropy_improvement_explicit` |
| `AreaLaw/CollarEntropy/BoxExponent/RectangleBootstrapGeometry.lean` | `exists_rectangleBootstrapScanner_geometry` → `rectangleBootstrapScanner_geometry_of_threshold_le` |
| `AreaLaw/CollarEntropy/BoxExponent/RectangleSourceEntropy.lean` | `exists_weakRectangle_source_entropy_bounds` → `weakRectangle_source_entropy_bounds` |
| `AreaLaw/CollarEntropy/BoxExponent/SourceBootstrapEntropy.lean` | `exists_sourceBootstrap_entropy_improvement` → `sourceBootstrap_entropy_improvement_explicit` |
| `AreaLaw/CollarEntropy/ChargePoints/GenericChargeEnergy.lean` | `exists_actualCharge_energy_coefficients` → `actualCharge_energy_coefficients_of_threshold_le` |
| `AreaLaw/CollarEntropy/ChargePoints/RoughSelectedDensity.lean` | `exists_rough_selectedDensity_principal` → `rough_selectedDensity_principal_of_threshold_le` |
| `AreaLaw/CollarEntropy/ChargePoints/RoughSelectionBudget.lean` | `exists_source_actualScan_suppliedPrevector_endpoint_budget` → `source_actualScan_suppliedPrevector_endpoint_budget_of_threshold_le` |
| `AreaLaw/CollarEntropy/ChargePoints/SourceRoughSelection.lean` | `exists_sourceTarget_selected_actualCharge_rough_comparison` → `sourceTarget_selected_actualCharge_rough_comparison_explicit` |
| `AreaLaw/CollarEntropy/ChargePoints/SourceSelectedEnergy.lean` | `exists_sourceTarget_selected_actualCharge_density_energy` → `sourceTarget_selected_actualCharge_density_energy_explicit` |
| `AreaLaw/CollarEntropy/ChargePoints/SourceSelectedSharpComparison.lean` | `exists_sourceTarget_selected_actualCharge_sharp_comparison` → `sourceTarget_selected_actualCharge_sharp_comparison_explicit` |
| `AreaLaw/CollarEntropy/ChargePoints/SourceSelectedSharpEnergy.lean` | `exists_sourceTarget_selected_actualCharge_sharp_energy` → `sourceTarget_selected_actualCharge_sharp_energy_explicit` |
| `AreaLaw/CollarEntropy/ChargePoints/StrongSelectedDensityPower.lean` | `exists_final_principalDensity_le_eightNu` → `final_principalDensity_le_rpow_of_finalPrincipalDensityThreshold_le`; `exists_final_selectedDensity_le_eightNu` → `final_selectedDensity_le_eightNu_of_finalSelectedDensityThreshold_le` |
| `AreaLaw/CollarEntropy/CollarInformation/SourceFinalInformation.lean` | `exists_sourceTarget_actual_mutualInformation_bound` → `sourceTarget_actual_mutualInformation_bound_explicit`; `exists_sourceTarget_finalScale_mutualInformation` → `sourceTarget_finalScale_mutualInformation_explicit` |
| `AreaLaw/CollarEntropy/CollarInformation/TemplateFinalInformation.lean` | `exists_sourceTarget_finalScale_mutualInformation_of_rounded_scales` → `sourceTarget_finalScale_mutualInformation_of_rounded_scales_explicit`; `exists_template_final_mutualInformation_of_boxEntropy` → `template_final_mutualInformation_of_boxEntropy_explicit` |
| `AreaLaw/CollarEntropy/CollarInformation/TemplateSourceEntropy.lean` | `exists_template_final_source_entropy_bounds_of_boxEntropy` → `template_final_source_entropy_bounds_of_boxEntropy`; `exists_template_source_entropy_bounds` → `template_source_entropy_bounds` |
| `AreaLaw/CollarEntropy/NormComparisons/ActualRoughLowerPrevector.lean` | `exists_actualScan_rough_lower_norm` → `exists_actualScan_rough_lower_norm_of_weight` |
| `AreaLaw/CollarEntropy/NormComparisons/SourceActualTerminalEntropy.lean` | `eventually_source_actualTerminal_preEntropy_bounds` → `source_actualTerminal_preEntropy_bounds_of_truncationEntropyThreshold_le` |
| `AreaLaw/CollarEntropy/NormComparisons/SourceTargetSharpMoments.lean` | `exists_truncated_target_sharp_moments_of_targetSharpMomentThreshold_le` → `truncated_target_sharp_moments_explicit` |
| `AreaLaw/Operators/RestoringOperator/GoodRealization.lean` | `exists_good_realization` → `good_realization_of_threshold_le`; `exists_one_add_sq_mul_exp_neg_rpow_le` → `one_add_sq_mul_exp_neg_rpow_le_polyStretchedExpBound` |
| `AreaLaw/Operators/RestoringOperator/LatticeRestoring.lean` | `exists_restoringOperator_estimates` → `restoringOperator_estimates` |
| `AreaLaw/Operators/RestoringOperator/RadiusBound.lean` | `exists_amplificationRadius_le` → `amplificationRadius_le_coefficient_mul_rpow` |
| `AreaLaw/Operators/RestoringOperator/TypicalProjectors.lean` | `exists_typicalProjection_failure_le_inv_pow` → `typicalProjection_failure_le_inv_pow_of_threshold_le`; `exists_typicalProjection_failure_le_stretchedExp` → `typicalProjection_failure_le_stretchedExp`; `exists_typicalProjectors_three_cuts` → `typicalProjectors_three_cuts_of_threshold_le` |
| `AreaLaw/OriginalNestedPatchEntropy.lean` | `SquareEntropyAreaLaw.exists_nestedPatch_entropy_le` → `nestedPatch_entropy_le` |
| `AreaLaw/Polygons/SafeRectangles/RoundedClearance.lean` | `exists_rounded_clearance_threshold` → `rounded_clearance_of_threshold_le`; `exists_rounded_clearance_threshold` → `rounded_clearance_of_threshold_le` |
| `AreaLaw/Scanner/Histories/BadHistoryAsymptotics.lean` | `eventually_badHistory_bound_le_rpow` → `badHistory_bound_le_rpow_of_threshold_le` |
| `AreaLaw/Scanner/Rounds/FinalSharpTransportSmallness.lean` | `exists_finalSharp_transport_smallness` → `finalSharp_transport_smallness_of_threshold_le` |
| `AreaLaw/Scanner/Rounds/FixedWeightTransportSmallness.lean` | `exists_fixedWeightFour_transport_smallness` → `fixedWeightFour_transport_smallness_of_threshold_le` |
| `AreaLaw/Scanner/Statuses/ActualMarginalTails.lean` | `exists_truncated_regionState_moment_tail_bounds` → `truncated_regionState_moment_tail_bounds_explicit` |
| `AreaLaw/Scanner/Statuses/SubsystemDimensionScale.lean` | `eventually_transportLogDimBound_roundedLogRadius_le` → `transportLogDimBound_roundedLogRadius_le` |
| `AreaLaw/Scanner/Statuses/TargetTypicalWindow.lean` | `exists_truncated_target_typical_window_of_targetTypicalWindowThreshold_le` → `truncated_target_typical_window_explicit` |

## Other removed declarations

| File in `TNLean/PEPS/` | Removed |
|------|---------|
| `Approximation/Cells/AngularAnnularCells.lean` | `exists_annularLayer_square_cover` |
| `Approximation/Cells/AngularCellGeometry.lean` | `AngularGrid.exists_angular_cell_reset_width` |
| `Approximation/Cells/AngularGridCells.lean` | `AngularGrid.touches_mem_candidateIndices_scaled` |
| `Approximation/Cells/AngularResetWidth.lean` | `exists_angular_reset_width_bound` |
| `Approximation/Cells/CellPartitionCount.lean` | `exists_cellChildSide_le_rpow`, `one_lt_cellPowerThreshold` |
| `Approximation/DoubledHamiltonian/SwappedPlaneInteraction.lean` | `PlaneInteraction.swapped_doubled_boundary_bound_edgeBoundary` |
| `Approximation/DyadicHierarchy/DyadicLifetimeIncidence.lean` | `card_gates_le_of_near` |
| `Approximation/DyadicHierarchy/DyadicRouting.lean` | `DistributedOperatorContraction.degreeBounded_of_arity_and_lifetime`, `DistributedOperatorContraction.degreeBounded_of_card_incidentDistributedLinks_le` |
| `Approximation/Exact/ExactSquareRepresentation.lean` | `exists_uniform_small_size_approximation` |
| `Approximation/FrameChanges/DyadicDirectRepaintingStep.lean` | `exists_isDirectRepaintingRatio`, `exists_isProtocolConstants_isDirectRepaintingRatio`, `isDirectRepaintingRatio_directRepaintingRatio` |
| `Approximation/FrameChanges/DyadicPointTreatmentReadingStep.lean` | `pointTreatment_step_reading_of_le` |
| `Approximation/FrameChanges/DyadicPointTreatmentStep.lean` | `pointTreatment_step` |
| `Approximation/FrameChanges/DyadicProtocolTrajectory.lean` | `card_participation_le_of_eventUses`, `norm_trajectory_sub_stackRef_le`, `EncodedFrame.exists_steps_of_hasBoundedChange` |
| `Approximation/FrameChanges/DyadicResizeStep.lean` | `resize_step`, `resize_step_reading_of_le` |
| `Approximation/FrameChanges/DyadicTreatedFrameDescriptions.lean` | `isTrueVertex_of_mem_treatedTrueVertices` |
| `Approximation/FrameChanges/GuideFramePatchData.lean` | `GuideFrameRewrite.IsSupplied`, `IsSupplied.patchData`, `PlaneConditions.exists_originalCircuit_of_isSupplied` |
| `Approximation/Frames/SheetStack.lean` | `EncodedFrame.norm_op_liftOne_stackRef_sub_le`, `EncodedFrame.norm_op_liftTwo_stackRef_sub_le`, `EncodedFrame.norm_stackRef` |
| `Approximation/Frames/SheetStackEndpoints.lean` | `EncodedFrame.HasBoundedChange` |
| `Approximation/Frames/SheetStackRawInitial.lean` | `EncodedFrame.exists_originalCircuit_initial_of_holes_eq_nil`, `EncodedFrame.norm_framesRef_of_holes_eq_nil` |
| `Approximation/Guides/DyadicBlockFootprints.lean` | `exists_blockGuide_footprintRatio`, `exists_directRepainting_footprintRatio`, `exists_resizing_footprintRatio`, `exists_resizing_footprintRatio_mixed`, `mem_Icc_of_mem_holeRadius_pair` |
| `Approximation/Guides/DyadicEventScheduleOrder.lean` | `rank_le_of_mem_take` |
| `Approximation/Guides/DyadicFootprintScaling.lean` | `blockGuide_eq_blockSlot`, `blockGuide_eq_classRep`, `exists_footprintRatio`, `exists_hasTwoOwnerFootprints_Icc`, `isCompact_footprintJointSet` |
| `Approximation/Guides/DyadicFootprintTemplates.lean` | `comp_auxWords`, `comp_mainWords`, `exists_pointTreatment_footprintRatio`, `exists_pointTreatment_footprintRatio_iUnion` |
| `Approximation/Guides/DyadicLargeRepaintingGates.lean` | `GuidePatchRewrite.IsLargeRepaintingStep`, `IsLargeRepaintingStep.uses`, `card_gates_le_of_repaintingRewrites`, `exists_bulkStep`, `exists_largeRepaintingStep_of_cover`, `exists_pointTreatment`, `levelBaseline`, `repaintingUses_of_mem_localLabels` |
| `Approximation/Guides/DyadicPatchRewriteGates.lean` | `GuidePatchRewrite`, `GuidePatchRewrite.IsDirectRepainting`, `IsDirectRepainting.uses`, `GuidePatchRewrite.IsJunctionResize`, `IsJunctionResize.uses`, `GuidePatchRewrite.parties_subset`, `blockIndex_of_dist_blockCorner_lt`, `card_gates_le_of_guidePatchRewrites`, `exists_directRepainting`, `exists_junctionResize`, `junctionUses_of_blockGuide_eq`, `net_count_eq`, `repaintingUses_of_blockGuide_eq` |
| `Approximation/Guides/DyadicProtocolConstants.lean` | `exists_isProtocolConstants` |
| `Approximation/Guides/DyadicProtocolParties.lean` | `participation_le_of_repaintingRewrites` |
| `Approximation/Guides/DyadicReadingFootprints.lean` | `HasLineWalls.eventually_eq_of_sameSide`, `HasLineWalls.finite_genericReadings`, `IsDisplacedReading.of_sameSide`, `exists_blockGuide_footprintRatio_reading`, `exists_directRepainting_footprintRatio_reading`, `exists_pointTreatment_footprintRatio_iUnion_reading`, `exists_pointTreatment_footprintRatio_reading`, `exists_resizing_footprintRatio_mixed_reading`, `exists_resizing_footprintRatio_reading`, `hasLineWalls_footprintTemplate`, `resizeRatio_pos` |
| `Approximation/Guides/DyadicSmallPatchCovers.lean` | `exists_footprint_two_owners`, `exists_footprint_two_owners_guide`, `exists_footprint_two_owners_param`, `exists_pos_le_max_dist_of_inter_eq_empty` |
| `Approximation/Guides/DyadicUnmodifiedVertices.lean` | `mem_auxWords_of_mem_auxSteps`, `mem_mainWords_of_mem_mainSteps` |
| `Approximation/HoleEncoder.lean` | `HoleEncoderTag`, `card_holeEncoderTag`, `card_holeEncoderTag_le`, `coordinateResetMatrix`, `coordinateResetMatrix_gram`, `holeEncoder`, `holeEncoder_apply`, `holeEncoder_empty`, `holeEncoder_eq_zero_of_complement_ne`, `holeEncoder_eq_zero_of_not_reset`, `holeEncoder_gram`, `holeEncoder_norm_eq_of_mem`, `holeEncoder_norm_eq_projector`, `holeEncoder_norm_le`, `holeEncoder_opNorm_le_one`, `holeEncoder_zero_spaces`, `inner_mulVec_gram`, `norm_mulVec_eq_of_gram_eq`, `stacked_matrix_gram`, `identityHoleEncoder`, `identityHoleEncoder_gram`, `identityHoleEncoder_mulVec`, `identityHoleEncoder_norm` |
| `Approximation/Information/AngularInformationFromCollar.lean` | `angularScale_eq` |
| `Approximation/Information/AngularInformationReset.lean` | `angular_information_reset_of_resetThreshold_le`, `exists_angular_information_reset` |
| `Approximation/Information/AngularSingleScaleReset.lean` | `angular_single_scale_reset_of_sublinearCollarBoundAt`, `exists_angular_single_scale_reset_of_sublinearCollarBound` |
| `Approximation/Information/AngularWholeCellInformation.lean` | `exists_mutualInformation_selectedRegion_le_square_of_sublinearCollarBound`, `mutualInformation_selectedRegion_le_square_of_sublinearCollarBoundAt` |
| `Approximation/Information/CellConditionalInformationFromGap.lean` | `cell_conditionalMutualInformation_le_square_closed` |
| `Approximation/Information/CoarseInformationFromGap.lean` | `coarseInformationConstantClosed`, `coarseInformationThresholdClosed`, `coarse_mutualInformation_le_closed`, `coarse_mutualInformation_le_translated_square` |
| `Approximation/Information/ConditionalTwoFamilies.lean` | `regionEntropy_conditional_le_two_mul_card_mul_log` |
| `Approximation/Information/InformationReset.lean` | `SquareInteraction.information_reset` |
| `Approximation/Information/RangeAngularInformation.lean` | `rangeAngularScale_eq` |
| `Approximation/Information/RangeInformationReset.lean` | `PlaneInteraction.information_reset` |
| `Approximation/Information/SquareCellConditionalInformation.lean` | `cell_conditionalMutualInformation_le_square_of_sublinearCollarBoundAt_explicit` |
| `Approximation/PatchRewrite/SiteChainMonomials.lean` | `EncodedFrame.prod_map_one_kronecker` |
| `Approximation/Protocol/DyadicProtocol.lean` | `IsDistributionProtocol.retained_norm_and_trace_le`, `DyadicProtocol.participation_le_of_uses` |
| `Approximation/Protocol/DyadicProtocolCompression.lean` | `DyadicProtocol.toDistributedConstruction_circuit_induction` |
| `Approximation/Protocol/DyadicProtocolFinalReadout.lean` | `blockIndex_one_cellCenterPos`, `unitLevelFrame`, `unitLevelFrame_owner`, `unitLevelFrame_owner_injective` |
| `Approximation/Protocol/DyadicProtocolInitialStep.lean` | `rawHolder` |
| `Approximation/Routing/VectorColumn.lean` | `exists_fixInput_stateCoeff_of_traceNorm_sub_pure_le`, `operatorCoeff_mulVec_single`, `stateCoeff_fixInput` |
| `Approximation/SheetSplitting.lean` | `EncodedFrame.exists_sheetSplitting`, `EncodedFrame.exists_sheetSplitting_rpow` |
| `AreaLaw/AmplificationCutClearance.lean` | `amplificationBound_of_radius_output` |
| `AreaLaw/AmplificationProof.lean` | `uniformAreaLaw_of_collar_twoFamilies` |
| `AreaLaw/AreaLawExplicitConstant.lean` | `uniformAreaLaw_of_twoFamilies` |
| `AreaLaw/BirthRegions/BirthTemplates/BeltReplacementTemplates.lean` | `eventually_beltReplacementScaleLimit`, `exists_belt_replacement_templates` |
| `AreaLaw/BirthRegions/BirthTemplates/BirthSeparationAtoms.lean` | `exists_pos_common_contact_dichotomy` |
| `AreaLaw/BirthRegions/BirthTemplates/BirthSeparationInitial.lean` | `exists_birthSeparation`, `exists_birthSeparation_of_initialIsolatedStars` |
| `AreaLaw/BirthRegions/BirthTemplates/BirthSeparationReplacement.lean` | `exists_pos_contact_dichotomy`, `exists_pos_forall_of_finite`, `exists_pos_le_norm_sub_away_from_intPoints` |
| `AreaLaw/BirthRegions/BirthTemplates/DescendantCutClearance.lean` | `descendant_birthTemplate_cutClearance`, `initialBelt_birthTemplate_cutClearance` |
| `AreaLaw/BirthRegions/BirthTemplates/PrimaryBirthTemplates.lean` | `eventually_primaryScaleLimits`, `le_primaryScannerScale` |
| `AreaLaw/BirthRegions/Fans/CellFanCycle.lean` | `cellFanRunRegion_sdiff_radials_pairwise_disjoint` |
| `AreaLaw/BirthRegions/Fans/CellFanRays.lean` | `cellFanEnd_eq_cellFanStart_of_noncentral_radial_mem_of_ne`, `cellFanEnd_sameRay_iff`, `cellFanPolygon_mem_iff_of_mem_radial`, `cellFanRay`, `cellFanRay_injective`, `end_ne_zero` |
| `AreaLaw/BirthRegions/Fans/CellFanSectors.lean` | `cellFanPolygon_exists_affineBasis`, `triangle_exists_affineBasis_of_nonempty_interior` |
| `AreaLaw/BirthRegions/Fans/ElementarySideReciprocity.lean` | `elementarySideOpponent_reciprocal_iff` |
| `AreaLaw/BirthRegions/FinalRegions/RepairFinalRegionTransport.lean` | `repairFinalRegion_eq_current_oldInclusion_of_isEmpty` |
| `AreaLaw/BirthRegions/FinalRegions/RepairNonprimaryRetainedCount.lean` | `repairRetainedCountConstant_pos` |
| `AreaLaw/BirthRegions/FinalRegions/RepairTermination.lean` | `card_repairStageExceptionalSites_le_prefix`, `exists_uniform_isEmpty_repairStage_markIndex` |
| `AreaLaw/BirthRegions/FinalRegions/RepairTotalMarkPrefixCount.lean` | `repairMarkCountConstant_pos` |
| `AreaLaw/BirthRegions/FinalRegions/TwoFamilyAssembly.lean` | `twoFamilyDecomposition_iff`, `twoFamilyDecomposition_of_one_le` |
| `AreaLaw/BirthRegions/InitialRegions/InitialActiveRays.lean` | `initialRegion_active_rays_card_even_and_le_eight`, `initialRegion_frontier_near_mark_iff_active_successor` |
| `AreaLaw/BirthRegions/InitialRegions/InitialRegionBoundaries.lean` | `initialOpenRegion_frontier_avoid_lattice` |
| `AreaLaw/BirthRegions/InitialRegions/InitialSectorAssignment.lean` | `binaryPermutation_changes_even`, `initialRegion_sector_assignment_changes_even` |
| `AreaLaw/BirthRegions/Layers/InitialPrimaryErrorSum.lean` | `primaryErrorSumConstant_pos` |
| `AreaLaw/BirthRegions/Layers/LocalLayers.lean` | `dyadicNeighborhood_union_iUnion_fineCells_eq_univ` |
| `AreaLaw/BirthRegions/Layers/MeshGeometry.lean` | `affineMesh_segment_dist_ge_of_not_mem` |
| `AreaLaw/BirthRegions/RepairStages/InitialBeltCount.lean` | `initialBeltCountConstant_pos` |
| `AreaLaw/BirthRegions/RepairStages/RepairCurrentRegions.lean` | `isClosed_repairRemovalSet`, `isOpen_repairStage_current` |
| `AreaLaw/BirthRegions/RepairStages/RepairDepth.lean` | `exists_repair_descendant_count_bound`, `exists_repair_descendant_count_layer_bound` |
| `AreaLaw/BirthRegions/RepairStages/RepairStageSites.lean` | `finite_and_card_repairStage_retainedRegionIndex_le` |
| `AreaLaw/BirthRegions/RepairStages/SimultaneousRepair.lean` | `eventually_repairHalfSide_margins` |
| `AreaLaw/BoundaryTheorem.lean` | `amplificationBound_iff_forall_exists_amplificationBoundAt`, `uniformAreaLaw_of_collar_amplification_twoFamilies` |
| `AreaLaw/Collar/Scales/FinalScannerAdmissibility.lean` | `two_le_finalScannerAdmissibilityThreshold` |
| `AreaLaw/Collar/Scales/FinalSharpErrorPower.lean` | `eventually_finalSharp_log_cost_le`, `finalSharp_error_exponents`, `two_le_finalSharpErrorThreshold` |
| `AreaLaw/Collar/Scales/RadiusAsymptotics.lean` | `isLittleO_roundedLogRadius_rpow` |
| `AreaLaw/Collar/Scales/RadiusScales.lean` | `collar_add_radius_isLittleO`, `exists_collar_radius_threshold` |
| `AreaLaw/Collar/Scales/SharpMomentScale.lean` | `exists_eventually_rpow_le_mul_K`, `two_le_momentRadiusThreshold`, `exists_final_a_le_moment_radius`, `finalMomentRadiusThreshold`, `final_a_le_moment_radius_of_finalMomentRadiusThreshold_le`, `final_scanner_moment_margin` |
| `AreaLaw/Collar/Scales/SourceDensityScale.lean` | `final_principalDensity_margins` |
| `AreaLaw/Collar/Scales/SourceSelectedEnergyPower.lean` | `exists_final_selectedEnergy_add_remainder_le_rpow`, `final_selectedEnergy_margins`, `selectedEnergy_add_remainder_le` |
| `AreaLaw/CollarEntropy/BoxExponent/BootstrapPrincipalEnergyBounds.lean` | `exists_bootstrap_energy_expression_bound` |
| `AreaLaw/CollarEntropy/BoxExponent/BootstrapRoundBound.lean` | `pow_initialBoxBootstrapRoundBound_mul_le` |
| `AreaLaw/CollarEntropy/BoxExponent/ExponentBootstrap.lean` | `exists_uniform_boxError_bound_of_eventual_improvement`, `exists_uniform_power_bound_mono`, `exists_uniform_power_bound_of_eventual_improvement` |
| `AreaLaw/CollarEntropy/ChargePoints/ActualChargeEntropySum.lean` | `actualCharges_integral_bound_planeDomainGraph` |
| `AreaLaw/CollarEntropy/ChargePoints/ActualSelectedChargeEnergy.lean` | `actualCharges_selection_energy_planeDomainGraph`, `actualCharges_selection_planeDomainGraph` |
| `AreaLaw/CollarEntropy/CollarInformation/ActualCollarInformation.lean` | `terminalPartition_collar_entropy_identity` |
| `AreaLaw/CollarEntropy/CollarInformation/CollarInformation.lean` | `ManyBody.regionMutualInformation_le_add_of_traceDistance_le_rpow`, `sublinearCollarBound_iff_exists_sublinearCollarBoundAt`, `sublinearCollarBound_of_mutualInformation_le` |
| `AreaLaw/CollarEntropy/CollarInformation/PhysicalCollarInformation.lean` | `sublinearCollarBound_real_of_initial` |
| `AreaLaw/CollarEntropy/CollarInformation/SourceFinalInformation.lean` | `sourceFinalInformationConstant_pos` |
| `AreaLaw/CollarEntropy/CollarInformation/TemplateFinalInformation.lean` | `collarConstant_pos` |
| `AreaLaw/CollarEntropy/NormComparisons/ActualSharpUpper.lean` | `exists_actualScan_schmidtBellPrevector_sharp_upper` |
| `AreaLaw/CollarEntropy/NormComparisons/SourceTargetSharpMoments.lean` | `exists_truncated_target_sharp_moments` |
| `AreaLaw/Operators/RestoringOperator/GoodRealization.lean` | `amplification_scale_bounds` |
| `AreaLaw/Operators/RestoringOperator/RadiusBound.lean` | `amplificationRadiusCoefficient_nonneg` |
| `AreaLaw/Polygons/SafeRectangles/InitialBoxEstimate.lean` | `boxEntropy_antitone` |
| `AreaLaw/Polygons/SafeRectangles/RoundedClearance.lean` | `exists_safe_shell_cells_of_rounded_scales` |
| `AreaLaw/Polygons/SafeRectangles/SafeRectangleDilation.lean` | `IntRect.partial_row_entropy_le`, `exists_regionEntropy_weak_rectangle_shell_le_rpow` |
| `AreaLaw/Scanner/Histories/BadHistoryUnion.lean` | `sum_historyWeight_bad_old_planeDomainGraph_le` |
| `AreaLaw/Scanner/Histories/OffsetDilution.lean` | `historyWeight_mixture_event_le` |
| `AreaLaw/Scanner/Histories/PhysicalChargeAncestry.lean` | `bad_bandState_has_long_chargeAncestry_planeDomainGraph` |
| `AreaLaw/Scanner/Histories/SelectedChainProbability.lean` | `sum_chargePathWeight_le_sum_of_selected_cover` |
| `AreaLaw/Scanner/Rounds/ActualParameterIntegral.lean` | `aestronglyMeasurable_Icc_actualChargeEntropyDefect`, `aestronglyMeasurable_actualChargeEntropyDefect`, `integrableOn_Icc_actualChargeEntropyDefect` |
| `AreaLaw/Scanner/Rounds/ActualRoundEntropy.lean` | `actualRounds_entropy_integral_le_planeDomainGraph` |
| `AreaLaw/Scanner/Rounds/ActualRoundSplits.lean` | `actualFillScanRound_card_splitNew_le`, `actualFillScanRound_card_splitOld_le`, `actualFillScanRound_splitNew_incidence`, `actualFillScanRound_splitOld_incidence`, `actualFillScanRound_splitWeight_le` |
| `AreaLaw/Scanner/Rounds/ActualRoundTransport.lean` | `actualRounds_transport_planeDomainGraph` |
| `AreaLaw/Scanner/Rounds/ActualScanMeasures.lean` | `actualChargeScanRound_globalLowDefectProjection_mass_ge`, `norm_filteredVector_actualChargeData` |
| `AreaLaw/Scanner/Rounds/AugmentedReplicaPrevectorProperties.lean` | `labelProj_auxiliary_mulVec_augmentedReplicaPrevector` |
| `AreaLaw/Scanner/Rounds/ChargeEntropyCost.lean` | `chargeEntropyCost_eq_cmi_of_subset` |
| `AreaLaw/Scanner/Rounds/FinalSharpTransportSmallness.lean` | `two_le_finalSharpTransportThreshold` |
| `AreaLaw/Scanner/Statuses/PrefixComparison.lean` | `positiveDepthPrefix_subset_truncationSet` |
| `AreaLaw/Scanner/Statuses/ReceivingRegions.lean` | `oldChargeState_augmentedPartition_eq_target_near_middle`, `state_augmentedPartition_eq_target_near_middle` |
| `AreaLaw/Scanner/Statuses/StatusMarginalMoments.lean` | `exists_source_statusMarginal_moment_bounds`, `exists_truncated_statusMarginal_moment_bounds` |
| `AreaLaw/Scanner/Statuses/SubsystemDimensionScale.lean` | `exists_transportLogDimBound_log_four` |
| `AreaLaw/Scanner/Statuses/TargetTypicalWindow.lean` | `exists_truncated_target_typical_window`, `exists_truncated_target_typical_window_uniform_in_q` |

## One record for each repeated hypothesis list

The gapped ground vectors of the model are now the predicate `IsPlaneGroundState R J Δ Ω`; the
square-grid family `IsRangeSquareGroundState` is that predicate at the integer square. The
conclusion of Proposition 9.6 is the record `CollarEstimate`, that of Proposition 10.2 is
`AmplifiedEstimate`, and `SublinearCollarBoundAt`, `AmplificationBoundAt` quantify them over the
model. The PEPS information estimates are proved once from these records: the cell bound gives the
annular induction, and the square grid follows from the plane. This removed the versions
conditional on an unproved collar bound:

| Module | Deleted declarations |
|---|---|
| `Approximation/Information/AngularInformationFromCollar.lean` | `angularInformationBound_of_sublinearCollarBound`, `angularInformationBound_of_sublinearCollarBoundAt_le`, `angularThreshold`, `exp_one_le_angularThreshold`, `isAngularScale_of_sublinearCollarBoundAt_le`, `isAngularScale_of_sublinearCollarBoundAt_le_explicit` |
| `Approximation/Information/AngularSingleScaleReset.lean` | `angularSingleScaleThreshold`, `exp_one_le_angularSingleScaleThreshold` |
| `Approximation/Information/CoarseInformation.lean` | `coarse_mutualInformation_le_of_sublinearCollarBound`, `coarse_mutualInformation_le_square_of_sublinearCollarBound`, `exists_sublinearCollarBoundAt_amplificationBoundAt` |
| `Approximation/Information/SquareCellConditionalInformation.lean` | `cell_conditionalMutualInformation_le_square_of_sublinearCollarBoundAt`, `exists_cell_conditionalMutualInformation_le_square_of_sublinearCollarBound` |
| `AreaLaw/AmplificationProof.lean` | `amplificationBound_explicit` |
| `AreaLaw/CollarEntropy/CollarInformation/PhysicalCollarInformation.lean` | `sublinearCollarBound_real_of_boxEntropy` |

## Duplicate proofs in `PEPS/Injectivity`

The spanning trees, roots and boundary coordinates of a cut torus are the record
`TorusCutCoordinates`. One theorem, `exists_unitary_sector_representations`, gives the unitary
sector decomposition of the regular and semi-regular representations.
`exists_accessibleVirtualSite` was a case of `exists_accessibleCoordinates`.

| Module | Deleted or moved declarations |
|---|---|
| `Injectivity/Entropy/TorusPhysicalLocalEquivalence.lean` | `IsGIsometric.torusPhysicalCut_local_equivalence_of_isSimplyConnected_and_winding` |
| `Injectivity/Entropy/TorusSimplyConnectedPhysicalDensity.lean` | `exists_torusRegionBoundaryCoordinates_of_isSimplyConnected` |
| `Injectivity/Regular/RegularTorusSite.lean` | `IsGIsometric.exists_accessibleVirtualSite` |
| `Injectivity/SemiRegular/RegularFourier.lean` | `exists_unitary_leftRegular_matrix_blocks`, `exists_unitary_leftRegular_sector_representations` |
| `Injectivity/SemiRegular/RegularFourierMatrix.lean` | `fourier_matrix_intertwiner` |

## The typical state across a cut

The compressed state across a cut, its entropy, and the lower bound on the label mass of its
replicas are `typicalCutState`, `typicalCutEntropy` and `HasTypicalLabelMass`
(`AreaLaw/CollarEntropy/TypicalCutState.lean`). They were local definitions repeated in every
statement from the norm comparisons to the scanner. No declaration was removed.

## One conclusion for the small-patch rewrites

Every step theorem of the protocol now concludes with `HasFrameChange`, a bounded frame change with
bounded pair sources (`Approximation/Frames/FrameChange.lean`), instead of a list of six properties
of a circuit. The versions for supplied patches, for the chosen constants, and those that only
converted one form of the conclusion into the other are gone.

| Module | Deleted or renamed declarations |
|---|---|
| `Approximation/FrameChanges/DyadicDirectRepaintingStep.lean` | `IsProtocolConstants.directRepainting_step`, `directRepainting_step_isSourceBounded` → `directRepainting_step` |
| `Approximation/FrameChanges/DyadicPointTreatmentReadingStep.lean` | `pointTreatment_step_reading_isSourceBounded_of_le` → `pointTreatment_step_reading_of_le` |
| `Approximation/FrameChanges/DyadicPointTreatmentStep.lean` | `pointTreatment_step_isSourceBounded` → `pointTreatment_step` |
| `Approximation/FrameChanges/DyadicProtocolChanges.lean` | `directRepainting_isBoundedChange`, `isBoundedChange_of_birth`, `isBoundedChange_of_death`, `isBoundedChange_of_step` |
| `Approximation/FrameChanges/DyadicResizeStep.lean` | `resize_step_isSourceBounded` → `resize_step`, `resize_step_reading_isSourceBounded_of_le` → `resize_step_reading_of_le` |
| `Approximation/FrameChanges/DyadicSuppliedPatchSteps.lean` (deleted; the supplied patches are in `GuideFramePatchData.lean`) | `pointTreatment_step_supplied_of_le`, `resize_step_supplied_of_le` |
| `Approximation/FrameChanges/GuideFrameRewriteCircuit.lean` | `PlaneConditions.exists_originalCircuit_isSourceBounded` → `PlaneConditions.hasFrameChange` |

## Remaining repeated arguments

The marginal estimates of the truncated ground vector are proved once, at the named locality
constants of the companion library; the version with arbitrary constants `C₃`, `c₃` had no other
use. The disjointness and covering of the translated edge blocks are the general facts about a
region and its complement, and the two flux creation theorems of the torus share their three
identities on tree and cycle bonds.

| Module | Deleted declarations |
|---|---|
| `AreaLaw/Scanner/Statuses/ActualMarginalTails.lean` | `truncated_regionState_moment_tail_bounds_of_locality` |

## One choice of transport constants

The scanner statements quantified over five real numbers `c₀, Cent, eent, Cen, een` with `0 < c₀`
satisfying `FiniteFamilyTransportBound`. The only values ever used are the universal constants of
the companion library, `TensorPower.ReplicaTransport.transportThreshold` and its four companions.
The statements now use these values, the scanner applies `transport_finite_family_explicit`
directly, and the constants of the area law are functions of `q, R, J, Δ` alone. The logarithmic
coefficient and exponent of the two transport errors are `transportCapCoefficient` and
`transportCapExponent`, those of the charge energy `actualChargeEnergyCoefficient` and
`actualChargeEnergyExponent`. The theorems named `..._planeDomainGraph_of_finiteFamilyTransportBound`
lose the suffix.

| Module | Deleted or renamed declarations |
|---|---|
| `AreaLaw/Scanner/Rounds/ActualRoundTransport.lean` | `FiniteFamilyTransportBound`, `finiteFamilyTransportBound_explicit`, `exists_finiteFamilyTransportBound`, `exists_of_finiteFamilyTransportBound` |
| `AreaLaw/CollarEntropy/BoxExponent/PhysicalBoxBootstrap.lean` | `exists_boxEntropy_le_boxError_of_initial` → `boxEntropy_le_boxError_of_initial_explicit` |
| `AreaLaw/AreaLawExplicitConstant.lean` | `uniformAreaLawConstantExplicit`, `uniformAreaLaw_explicit` → `uniformAreaLawConstantClosed`, `uniformAreaLaw_closed`; `physicalBoxConstantClosed` → `Scan.physicalBoxConstantExplicit`; `uniformAreaLawConstantClosedAt`, `uniformAreaLaw_closed_of_le` → `uniformAreaLawConstantAt`, `uniformAreaLaw_explicit_of_le`; `uniformAreaLawConstantClosedAt_physicalBoxConstantClosed` |
| `AreaLaw/AreaLawElementaryConstant.lean` | `physicalBoxConstantClosed_le_elementary` → `physicalBoxConstantExplicit_le_elementary` |
| `Approximation/Information/CoarseInformationFromGap.lean` | `collarBoxConstantClosed` → `Scan.physicalBoxConstantExplicit` |

## A death is a birth read backwards

The separation estimates for a birth and for a death along an edge are the same, so
`band_step_guideFrame` (`Approximation/FrameChanges/DyadicTreatedFrameDescriptions.lean`) states
both conclusions once and replaces `bandBirth_step_guideFrame` and `bandDeath_step_guideFrame`.
The treated frames before and after a birth are compared once, in `treatedFrame_birth_and_death`
(`Approximation/Protocol/DyadicBandStepChanges.lean`); `bandDeath_hasFrameChange` applies it to
`BandOperation.reverse`.
