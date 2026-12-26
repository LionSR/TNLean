# Torus and graph special cases of the labelled-bond theorems

Several results after arXiv:1001.3807 were proved once for a simple torus graph with periods at least
three, or for one repeated tensor, and once for labelled, possibly parallel, bonds or site-dependent
tensors. The special cases now follow from the general theorems.

## Replacements

| Removed | Replacement |
|---|---|
| `IsGIsometric.exists_torusPhysicalCut_common_density_of_isSimplyConnected` | `IsGIsometric.exists_torusRegion_common_density` |
| `IsGIsometric.torusPhysicalCut_local_equivalence_of_isSimplyConnected` | `IsGIsometric.torusRegion_local_equivalence` |
| `IsGIsometric.torusClosureSuperpositionCut_stripe_local_equivalence` | `IsGIsometric.torusStripes_local_equivalence` |
| `IsGInjective.torusPhysicalCut_rank_zeroEntropy_of_isSimplyConnected` | `IsGInjective.torusRegion_rank_zeroEntropy` with `card_torusCrossingBond` |
| `IsGIsometric.exists_torusParentKernel_common_density_of_isSimplyConnected` | `IsGIsometric.exists_torusGroundState_common_density` |
| `IsGIsometric.torusParentKernel_local_equivalence_of_isSimplyConnected` | `IsGIsometric.torusGroundState_local_equivalence` |
| `IsGIsometric.torusParentKernel_stripe_local_equivalence` | `IsGIsometric.torusGroundState_stripes_local_equivalence` |
| `IsGInjective.torusParentKernel_rank_zeroEntropy_of_isSimplyConnected` | `IsGInjective.torusGroundState_rank_zeroEntropy` |
| `IsGInjective.exists_torusGClosure_sum_of_mem_parentKernel` | `IsGInjective.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan` |
| `IsGIsometric.exists_common_density_of_column`, `IsGIsometric.exists_common_density_of_row` | `closureIntertwinersExtend_of_column`, `closureIntertwinersExtend_of_row` with `IsGIsometric.exists_common_density_of_closureIntertwinersExtend` |
| `IsGInjective.torusLabelledPlaquetteParent_le_commutingClosureSpan`, `commutingClosureSpan_le_torusLabelledPlaquetteParentKernel` | `IsGInjective.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan` |
| `IsGInjective.torusLabelledPlaquetteParent_le_commutingClosureSpan_of_isSemiRegular` | `IsGInjective.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular` |

## Changes of hypotheses and conventions

- The torus entropy replacements hold for all periods at least two. The removed statements assumed
  periods at least three.
- The replacements count the labelled bonds that cross the region. For periods at least three these are
  the boundary edges of the simple graph, by `card_torusCrossingBond`.
- The ground-state replacements concern plaquette parents on labelled bonds.
- The removed column and row statements also covered noncommuting pairs of closure elements, which the
  source does not treat. The replacements cover commuting pairs only. The extension had no use.

The statements for simple graphs in `Injectivity/Entropy/RegularTwistedCutEntropy` are unchanged, and are
derived from `exists_twistedCutMatrix_common_density`. The projected cross Gram identity
`regularTwistedOpenRegionMatrix_projected_crossGram_of_connected` and the three lemmas on projected
weighted translations have no replacement; the unprojected identity remains. Uses were checked in this
repository only.

## All removed public declarations

Names are relative to `TNLean.PEPS`. A declaration absent from the table above served only a removed proof
and has no replacement.

`Graph/Cell/TorusComplementPathReplacement.lean`:
`exists_complementBoundaryLoops_of_integerExteriorCollarGraph_connected`,
`exists_complementBoundaryLoops_of_isSimplyConnected`.

`Graph/Holonomy/RegularBoundaryRoute.lean`:
`regularBoundaryRoute`, `regularBoundaryRoute_holonomy`, `regularBoundaryTreeRoute`,
`regularBoundaryTreeRoute_holonomy`, `regularCombinedBoundaryTransport`,
`regularCombinedBoundaryTransport_apply`, `regularCombinedBoundaryTransport_head`,
`regularCombinedBoundaryTransport_tail`.

`Graph/Holonomy/TorusRegionLiftGauge.lean`:
`regularRegionTreeCycleResidual_torusClosure_eq_one`, `regularRegionTreeGauge_eq_torusRegionLiftRootGauge`,
`torusRegionLiftRootGauge`, `torusRegionLiftRootGauge_gradient`.

`Graph/Walk/TorusComplementCycleWords.lean`:
`regularBoundaryCrossingAdj`, `regularBoundaryInsideVertex`, `regularBoundaryOutsideVertex`,
`regularCombinedBoundaryTransport_insideOutside`, `regularRegionCycleWord_eval_torusClosure_of_winding_eq`,
`torusBoundaryTreeRoute`, `torusBoundaryTreeRoute_holonomy`.

`Graph/Walk/TorusWalkWinding.lean`:
`regularWalkHolonomy_torusClosure_eq_of_winding_eq`.

`Injectivity/Boundary/FixedBoundaryFactorDensity.lean`:
`boundaryAncillaMap`, `boundaryAncillaMap_conjTranspose_mul`, `boundaryFactorSchmidtMatrix`,
`boundaryFactorSchmidtMatrix_apply`, `boundaryFactorSchmidtMatrix_mul_conjTranspose`,
`boundaryFactorSchmidtMatrix_submatrix_mul_conjTranspose`, `fixedBoundaryFactorDensity`,
`fixedBoundaryFactorDensity_properties`, `fixedBoundaryFactorDensity_submatrix_properties`,
`mul_unitary_transpose_mul_conjTranspose`, `normalized_reducedMatrix_eq_of_scalar`,
`vonNeumannEntropy_fixedBoundaryFactorDensity`.

`Injectivity/Boundary/RegularClosureSuperposition.lean`:
`exists_normalization_regularClosureSuperpositionState`, `regularClosureSuperpositionFactor`,
`regularClosureSuperpositionMap`, `regularClosureSuperpositionMap_conjTranspose_mul`,
`regularClosureSuperpositionMap_mul_projector`, `regularClosureSuperpositionState`,
`regularClosureSuperpositionState_eq_sum`, `regularClosureSuperpositionState_eq_sum_of_gram`.

`Injectivity/Entropy/RegularGInjectiveSimplyConnectedEntropy.lean`:
`IsGInjective.torusPhysicalCut_rank_zeroEntropy_of_isSimplyConnected`.

`Injectivity/Entropy/TorusComplementDisentangling.lean`:
`exists_unitary_torusComplementDisentangling_of_winding_eq`.

`Injectivity/Entropy/TorusControlledBoundaryDensity.lean`:
`torusControlledCut_normalized_reducedMatrix`, `torusControlledCut_normalized_renyiEntropy`,
`torusControlledCut_reducedMatrix_eq_trace_smul`.

`Injectivity/Entropy/TorusControlledBoundaryFactor.lean`:
`TorusCutCoordinates`, `exists_unitary_torusControlledBoundaryFactor_of_isSimplyConnected_and_winding`.

`Injectivity/Entropy/TorusPhysicalCutDensity.lean`:
`IsGIsometric.exists_torusPhysicalCut_common_density_of_isSimplyConnected_and_winding`,
`IsGIsometric.exists_torusPhysicalCut_density_transfer`.

`Injectivity/Entropy/TorusRegionLiftCoordinates.lean`:
`regularProjectorTwistedRegionMatrix_coordinates_of_torusRegionIntegerLift`,
`regularProjectorTwistedRegionMatrix_exists_normalized_ancilla_of_torusRegionIntegerLift`.

`Injectivity/Entropy/TorusSimplyConnectedPhysicalDensity.lean`:
`IsGIsometric.exists_torusPhysicalCut_common_density_of_isSimplyConnected`,
`IsGIsometric.torusPhysicalCut_local_equivalence_of_isSimplyConnected`,
`nonempty_torusCutCoordinates_of_isSimplyConnected`.

`Injectivity/Entropy/TorusStripDensity.lean`:
`IsGIsometric.exists_common_density_of_column`, `IsGIsometric.exists_common_density_of_row`.

`Injectivity/Entropy/TorusStripeLocalEquivalence.lean`:
`IsGIsometric.torusClosureSuperpositionCut_stripe_local_equivalence`,
`mem_compl_torusStripeInterior_iff_coordinate_zero`.

`Injectivity/Regular/RegularControlledBoundaryFactor.lean`:
`regularControlledComplementMatrix`, `regularControlledComplementMatrix_factorization`,
`regularControlledComplementMatrix_sum_factorization`, `regularControlledProjectorCutMatrix`,
`regularControlledProjectorCutMatrix_coordinates`,
`regularControlledProjectorCutMatrix_eq_native_contraction`,
`regularControlledProjectorCutMatrix_sum_factorization`, `regularReferenceRegionAncilla`,
`regularReferenceRegionAncilla_dotProduct`.

`Injectivity/Regular/RegularCycleControlledBoundary.lean`:
`regularComplementWalkControlMatrix`, `regularComplementWalkControlMatrix_mem_unitaryGroup`,
`regularCycleControlledBoundary`, `regularCycleControlledBoundaryMatrix`,
`regularCycleControlledBoundaryMatrix_mem_unitaryGroup`,
`regularCycleControlledBoundaryMatrix_mul_coordinates`,
`regularCycleControlledBoundaryMatrix_mul_coordinates_of_combined_relative_walk_words`.

`Injectivity/Regular/RegularCycleControlledSupport.lean`:
`exists_unitary_regionPhysicalProductMatrix_mul_cycleWords`,
`regularCycleControlledBoundaryMatrix_commute_localProjector`,
`regularCycleControlledBoundaryMatrix_commute_vertexTranslation`,
`regularCycleControlledBoundaryMatrix_maps_localProjector_range`,
`regularCycleControlledBoundary_coordinateTranslation`.

`Injectivity/Regular/RegularPhysicalCutTransfer.lean`:
`exists_positive_regularPhysicalCut_density_transfer`,
`regionPhysicalProductMatrix_mul_regularProjectorTwistedCutMatrix`,
`regionPhysicalProductMatrix_mul_regularProjectorTwistedRegionMatrix`,
`regularPhysicalCutMatrix_eq_physicalImage_regularProjectorTwistedCutMatrix`,
`regularProjectorTwistedCutMatrix`,
`regularProjectorTwistedCutMatrix_mul_regionPhysicalProductMatrix_transpose`.

`Injectivity/Regular/RegularPhysicalDensity.lean`:
`normalizedPhysicalImageDensity`, `normalizedPhysicalImageDensity_properties`,
`vonNeumannEntropy_normalizedPhysicalImageDensity`.

`Injectivity/Regular/RegularReferenceBoundaryDensity.lean`:
`RegularReferenceRegionLabels`, `regularReferenceBoundaryDensity`,
`regularReferenceBoundaryDensity_properties`, `regularReferenceRegionLabelsFintype`,
`regularRegionReferenceCoordinatesEquiv`, `renyiEntropy_regularReferenceBoundaryDensity`,
`star_dotProduct_regularReferenceRegionAncilla`, `vonNeumannEntropy_regularReferenceBoundaryDensity`.

`Injectivity/Regular/RegularTwistedRegionEntropy.lean`:
`regularClosureSuperpositionState_eq_twistedCut_sum`.

`Injectivity/Regular/RegularTwistedRegionProjectorCoordinates.lean`:
`regularProjectorOpenRegionMatrix_exists_normalized_ancilla`.

`ParentHamiltonian/Torus/Labelled/TorusLabelledParentGroundSpace.lean`:
`commutingClosureSpan_le_torusLabelledPlaquetteParentKernel`.

`ParentHamiltonian/Torus/Labelled/TorusLabelledParentSpanning.lean`:
`IsGInjective.exists_torusLabelledParent_exposed_cutSpace`,
`IsGInjective.torusLabelledPlaquetteParent_le_commutingClosureSpan`,
`IsGInjective.torusLabelledPlaquetteParent_le_commutingClosureSpan_of_isSemiRegular`,
`bondCoefficientExtraction_eq_zero_of_mem_plaquetteCutSpaces_not_flat`,
`torusLabelledPlaquetteGroundSpace_singleSite_slice_mem_range`.

`ParentHamiltonian/Torus/TorusParentGroundStateObservables.lean`:
`IsGInjective.exists_torusGClosure_sum_of_mem_parentKernel`,
`IsGInjective.torusParentKernel_rank_zeroEntropy_of_isSimplyConnected`,
`IsGIsometric.exists_torusParentKernel_common_density_of_isSimplyConnected`,
`IsGIsometric.torusParentKernel_local_equivalence_of_isSimplyConnected`,
`IsGIsometric.torusParentKernel_stripe_local_equivalence`.

`Tensor/GraphState/RegularBoundaryTransporter.lean`:
`regularBoundaryProjector_mul_weightedTranslation_mul_projector`,
`regularBoundaryWeightedTranslation_mul_projector`, `toMatrix_regularBoundaryRepresentation_mul_projector`.

`Tensor/GraphState/RegularTwistedRegionGram.lean`:
`regularTwistedOpenRegionMatrix_projected_crossGram_of_connected`.
