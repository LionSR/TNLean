# Long proofs in the two-dimensional area law and approximation files

This note lists the public declarations removed or restated while shortening proofs in
`TNLean/PEPS/AreaLaw/` and `TNLean/PEPS/Approximation/`, and the long proofs that were read and left
alone. No conclusion was weakened.

## Restated

`exists_local_planeConditions` moved to
`TNLean/PEPS/Approximation/FrameChanges/LocalRewrite.lean` and now treats an arbitrary set near which
a frame is changed; repainting, resize and point treatment are three uses of it.

## Removed

| Removed | Replacement |
|---------|-------------|
| `repairNextIter`, `exists_repairNextIter_eq`, `eq_of_forall_eq_next` in `BirthRegions/Stars/RepairStarModel.lean` | `eq_of_forall_eq_cellFanNext` in `BirthRegions/Fans/CellFanCycle.lean` |

## Read and left alone

No shorter mathematical argument was found for the following. Their length comes from independent
estimates or from genuinely different cases; cutting them into private lemmas would only move lines.

- `PEPS/Approximation/`: `DyadicProtocolAssembly`, `DyadicProtocolFromEvents`,
  `DyadicProtocolConsequences`, `DyadicLevelEvents`, `DyadicConicalFootprints`,
  `DyadicExchangeChange`, `TwoFamilyAssembly`, `LatticeAncillaTransport`,
  `SupportedPhysicalBufferGaussian`, `CellConditionalInformation`.
- `PEPS/AreaLaw/`: `RepairActualBirthTemplates`, `RepairStageStars`,
  `RepairReplacementLatticeCoverage`, `BirthSeparationInitial`, `InitialBoxEstimate`,
  `FinalSharpErrorBudget`, `GoodRealization`, `ActualRoundTransport`, `ActualSharpUpper`,
  `ActualSharpLowerPrevector`.

A second reading covered long proofs in the two directories, including `PEPS/AreaLaw/CollarEntropy/`.
No shorter argument was found for the following, for the reason given.

Assembly of estimates proved elsewhere, each used once; the length is in matching constants and
thresholds:

- `exists_snakeGridMPS_of_uniformAreaLaw`, `sourceTarget_selected_actualCharge_sharp_energy_explicit`,
  `sourceTarget_finalScale_mutualInformation_explicit`, `scannerStatement`,
  `bootstrap_principal_energy_bound_of_threshold_le`, `restoringTransport_estimates`,
  `regionEntropy_rectRegion_le_of_children`, `finalSharpError_le_powerEnvelope`;
- `exists_isDistributionProtocol_of_frames`, `largeSizeDyadicProtocol_of_angularScale`,
  `exists_isDistributionProtocol_of_largeRepaintings_of_le`,
  `coarse_mutualInformation_le_of_sublinearCollarBoundAt`,
  `cell_conditionalMutualInformation_le_of_sublinearCollarBoundAt`.

Geometry with different cases, where no two cases share an argument:

- `exists_mem_repairReplacementOpenRegion_of_mem_repairSquare`,
  `isTwoFamilyDecompositionConstant_twoFamilyConstant`,
  `exists_unique_initialRegion_sector_assignment`, `RepairMetricHypotheses.contact_subset_marks`,
  `repairStage_birth_templates_of_le`, `beltNormalize_symm_mem_beltCellMarks`;
- `cell_twoFamily_partition`, `regional_physicalBuffer_filter_twoSheet`,
  `edgeExchange_hasPairChange_of`, `resize_hasSourceBoundedChange_of_le`,
  `hasTwoOwnerFootprints_reading_pointTreated`,
  `exists_squarePatch_of_mem_iSup_dependentRegionCylinder`.

The bound of the truncated target entropy, `S(X) ≤ C n^(1+e) + n^(-247)`, is derived three times in
these files. Each derivation takes two or three lines, so a common lemma would not shorten them.

## Third reading of the area-law proofs

The remaining proofs of seventy lines or more in `TNLean/PEPS/AreaLaw/` were read. No public
declaration was removed or restated.

Shortened: `finalSelectedEnergyCap_le`, `roughBudget_le_source_power`, `goodOld_le_capacity`,
`energySum_le_of_leaf_bounds`, `mutualInformation_ancillaCopy_eq`,
`initialRegionColor_ne_of_segment_subset_inter`, `exists_unique_initialRegion_sector_run_assignment`,
`exists_unique_initialRegion_of_no_active_sector`, `exists_mem_facetPolygon_of_le_add`,
`actualScan_root_compressed_bandProduct`, and the private `exists_approximate_groundProjection` and
`restored_entropy_le_of_selected_rough_comparisons`. The distance from a point near a repair child to
the repaired mark, derived twice before, is now `dist_lt_of_mem_ball_repairChild`.

Read and left alone:

- `exists_actualScan_sharp_lower_norm` is used only by
  `exists_actualScan_suppliedPrevector_sharp_lower`, but it is the lower bound at a finite number of
  copies, with its explicit error, for an arbitrary prevector. The later theorem does not contain it.
- `eventually_actualScan_suppliedPrevector_rough_upper` and
  `eventually_actualScan_suppliedPrevector_sharp_upper` apply the same root decomposition to different
  norm estimates. A common statement would be as long as the two applications.
- `sourceBootstrap_entropy_le_of_rough_points`,
  `eventually_actualCharge_suppliedPrevector_sharp_comparison`,
  `actualCharge_energyError_le_planeDomainGraph`, `regionEntropy_le_of_rough_typical_comparisons`,
  `exists_initialBuffer_and_real_boxEntropy_recurrence`,
  `regionEntropy_le_of_collar_amplification_twoFamilies_at`, `mutualInformation_le_of_ancilla_unitary`,
  `amplification_scale_bounds_of_threshold_le` and
  `sum_actualCharge_integral_le_sum_actualRounds_entropyGain_planeDomainGraph` combine estimates proved
  elsewhere, each used once.
- `fineLayer_elementary_contact_match`, `beltCellFanRuns_interface_colors_ne`,
  `exists_elementarySide_opponent`, `initialRegion_isIsolatedStar`, `isIsolatedStar_repairChild` and
  `RepairMetricHypotheses.isIsolatedStar_succ` treat different geometric cases or conditions.

## Approximation: proofs of seventy lines or more

Every proof of this length in `TNLean/PEPS/Approximation/` has now been read. No public declaration
was removed or restated.

Shortened: `isChamberSquare_child`, `exists_swapped_doubled_planeInteraction`,
`exists_pointTreatment_planeConditions`, `exchange_ofFrames_bounded`,
`exists_closedSquare_cylinders_of_marginal_closeness`, `termOp_eq_smul_prod`,
`treatedFrame_birth_and_death`, `centralBirth_hasFrameChange_of`,
`exists_partyNetwork_of_contractedOperator` and
`dyadicOperatorNetworkAt_of_dyadicProtocolBoundsAt`. The last two share the proof that the error
constant of a protocol is nonnegative.

Read and left alone:

- `mutualInformation_le_of_annular_reset`, `markedSum_sparse_geometric`, `isStepChain_lensExchange`
  and `exists_termChain` combine estimates or steps proved elsewhere, each used once.
- `mutualInformation_selectedRegion_le_of_cell_bound` and
  `cell_conditionalMutualInformation_le_square_of_rectangle` identify the sampled regions of two
  descriptions of one grid. The identifications differ: the first is by cells and their owners, the
  second by a translation.
- `exists_directRepainting_planeConditions` and `exists_resize_planeConditions` are uses of
  `exists_local_planeConditions`; what remains is the verification of its different hypotheses.
- `adaptivePatchSupply_of_closedSquare_cylinders` transports a family of subspaces along an equality of
  regions; rewriting without naming the predicate fails, because the subspaces depend on the regions.
- `exists_largeRepainting_segment` compares the two ends of one segment with the states of the
  schedule, and more than half of `edgeExchange_step_guideFrame` is its statement.
- `lensExchange_clearance` and `mem_rimPattern_of_curve` treat different geometric cases.

## Two braid experiments on the torus

`exists_semiRegular_torusChargeFluxBraidExperiment` is not a second proof of
`IsGIsometric.exists_torusChargeFluxBraidExperiment`: it applies the latter to the regular
representation and adds the transport of the bonds, the local support of the return effect, and the
binary measurement on the original state.

## Injectivity: proofs of seventy lines or more

No public declaration was removed or restated.

Shortened:

- `source_path_transport` identified the end points of a step of the tree path by the same block for
  each of its seven steps.
- `ThreeBlockGeometry.complCoeff_combination_eq_zero` restated each sum before exchanging it.
- `overlapLeft_firstStrip_fiber_weightCombination_eq_zero` treated the two values of the outer label
  separately. The restriction to a fiber is multiplication by a constant, and one computation covers
  both. `overlapFiber_bridge_rightCoupling_eq_zero` applies the coefficient identity without restating it.
- `squareAnnularFlux_normalized_density_ne_vacuum` and `squareDualFlux_endpoint_immobile` share the
  argument that a left multiplication fixing one matrix and annihilating another separates their
  normalized Gram matrices.
- `squareDualPath_openCoefficient_eq` and `regularActualTwoChord_reverseTransport`.

`TorusAnnularFluxObstruction.lean` and `TorusLabelledFluxDetection.lean` in
`TNLean/PEPS/ParentHamiltonian/Torus/` prove the same separation of Gram matrices again. One shared
statement could replace the three copies.

Read and left alone:

- `IsGIsometric.exists_common_density_of_closureIntertwinersExtend`,
  `regularRegionChargeReferenceMatrix_mulVec_braided`, `shared_expansion`,
  `cutMap_reconstructedCutBoundary`, `openBoundary_cut_factorization` and `openBond_prod_eq_ite` are
  coordinate computations whose steps are each used once.
- More than half of `IsGIsometric.exists_torusThreePlaquetteMeasuredDoubleExchange` is its statement.
- `ThreeBlockGeometry.regionBlockedWeight_complement_eq_smul_constrained` already handles its boundary
  labels by one comparison.

## Chains with varying bond dimension and operator strings

- In `VaryingChainOverlapGauge.lean`, cancellation of an invertible matrix against a rectangular one is
  now two private lemmas. They shorten `exists_window_covariance`, `exists_gaugeEquiv_of_sameBondDim`
  and `exists_conjugation_of_sameBondDim`. Multiplication by a fixed matrix is Mathlib's
  `mulLeftLinearMap` and `mulRightLinearMap` instead of a map defined in each proof.
- `torusBondNetwork_westSouthOperatorString_eq` proved one statement about the ends of an interval
  twice, for columns and for rows. It is now the private lemma `interval_gauge`.

## Graph, tensor and the remaining area-law proofs

No public declaration was removed or restated.

Shortened:

- `exists_elimination_list` ran the same induction step for the west and for the south elimination. It
  now chooses the elimination first and has one induction step.
- `connected_squareDualUncrossedGraph_compl` separates the corners of a plaquette by one computation in
  each of its four cases.
- `regularTwistedOpenRegionMatrix_crossGram_of_connected` restated the same filtered sum at each step.
- `CellFanRun.exists_template` obtains the scale bound of the template by one chain of inequalities.

Read and left alone:

- `suppliedTarget_actualCharge_norm_bounds` is mostly its statement, and
  `reset_localized_filter_of_supported_gaussian` combines two results proved elsewhere.
- `angularPotential_vertical` and `torusNonseamGraph_compl_rectangle_connected` treat different cases.
- `IsUnitaryAxisSwapPEPS.radialBlocking_of_isPEPSBoundaryRFP`,
  `rowTransferOperator_mpo_localBoundaryMPOTensor_eq_smul`, and the two examples
  `exists_isotropic_isPEPSBoundaryRFP_isRowTransferFixedPoint` and
  `exists_isotropic_isPEPSBoundaryRFP_not_isRowTransferFixedPoint` are computations with different
  tensors.
- `insertedArc_step` and `exists_insertion_image` compare words on different arcs, and
  `component_eq_of_regionProportional` separates one linear combination.

## Examples

No public declaration was removed or restated.

Shortened:

- `quantumDoubleKLatticeBondTerm_right_eq_place` and the proof that the bond operators are supported on
  their bond use one formula for the matrix entries of a bond operator. The two endpoints of a
  horizontal bond are identified in one lemma instead of three times.
- `quantumDoubleGlobalRenormMatrix_mulVec_elementaryClosure` evaluates the sum over the disentangled
  bond colors directly, and `quantumDoublePeriodicBlockedCoeff_renormBonds` no longer restates its
  summand.
- `exists_regionGauge_eq` compares neighbouring gauge elements by one group identity in both
  directions.
- `twistedSection_iff_treeGauge` rewrites the two tree-gauge relations without restating them.
- `torusBondNetwork_rightRegularMatrix_closure` expands a torus network closed by regular-representation
  matrices. Four proofs about the quantum double each rewrote the closures by hand before.
- `sum_prod_rvbSiteTensor` compares the horizontal and the vertical bond labels by one argument.
- `honeycombMultigraphStabilizer_apply` no longer repeats its two products.

Read and left alone: `regionParentGroundSpace_czxPEPS_plaquettes`, `exists_honeycombFacePartition_iff`
and `stateCoeff_honeycombPlaquettePEPS`. Their steps are different from one another.
