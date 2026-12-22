# Audit: unused declarations, duplicated helpers and lint debt

**Date:** 2026-12-22
**Scope:** `TNLean/`

## Summary

- 52 declarations with no reference in the library, the blueprint or the documentation were
  deleted. None is cited by a `\lean{}` tag.
- 67 copies of a helper were merged into one shared declaration each.
- Unused local facts, deprecated names, numeric projections and long lines flagged by the
  linters were fixed.
- Every proof longer than 200 lines of code was split into private lemmas.
- The one-dimensional area-law comparator (`verification/area-law/`), whose solution imported a
  module that no longer exists, builds again, and the comparator accepts it.
- `Archive/BlockingPeriodicityCFII2.lean` imported a module that no longer exists and used former
  names of two QICLean definitions; it compiles again, as do the other three archive modules.
- Comments and notes were brought into line with the present modules; see the section on stale
  references.
- A second pass removed 102 more declarations, 91 further copies and 11 deprecated names, and
  381 option lines.
- Net change in Lean sources: 1,147 files, +16,395/−18,346 lines, a reduction of 1,951.

## Weakened hypotheses

The statements of all surviving declarations were compared with the previous ones: none
gained a hypothesis. These lost one that the proof never used:

- `spectralRadius_transferMap_smul` no longer assumes `c ≠ 0`.
- `ControlledZGauging.commPhase_eq_of_truncZ_endpoint_action` no longer assumes `1 ≤ W`;
  the blueprint statement was changed to match.
- 39 declarations, mostly on source-cut ranks of matrix product unitaries, assume
  `[Finite α]` in place of `[Fintype α]`; a few more drop an unused `DecidableEq` or
  `Fintype` section variable.

## Unused declarations

The removed `regionBlockedWeight_empty`, `twoBlockScalarProportional_one_of_empty` and
`twoBlockScalarProportional_one_of_univ` treated the empty region and the full vertex set in
the one-site comparison of arXiv:1804.04964, Section 3. The proof of the comparison does not
pass through them.

| File | Removed |
|------|---------|
| `Algebra/ComplexOfInt.lean` | `complexOfInt_add` |
| `Archive/BlockingPeriodicityCFII2.lean` | `unitalize_adjoint_fixedPoint_of_TP` |
| `MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/Query.lean` | `countQueries_unionOver` |
| `MPS/AreaLaw/GroundStateAlgorithm/RationalTensor/RationalViableFamilies.lean` | `viableMPSData`, `rationalViableMPSData` |
| `MPS/AreaLaw/LowEnergyAlgorithm/MPO/PingPongWordAlgebra.lean` | `coneMatrixReal_det`, `coneMat_posSemidef` |
| `MPS/AreaLaw/ProjectorFactorization/CutProductExpectation.lean` | `trace_cutProductState_mul_of_isSupportedOn_right` |
| `MPS/CanonicalForm/Periodic/CyclicSectors/UnitalCanonicalSpectrum.lean` | `unital_spectralSup_eq_one` (private) |
| `MPS/Examples/NonCartesianSectors/NeighboringTraceObstructionAmbientBlocks.lean` | `terminalSource_isInjective` (private), `terminalBlock_isInjective` |
| `MPS/Examples/Z3/Z3AnomalousDefectCompression.lean` | `pairTargetEis` |
| `MPS/FundamentalTheorem/Compression/SplitUniquenessGauge.lean` | `blockEntry_mul` |
| `MPS/FundamentalTheorem/PhysicalSupport/PhysicalSupportBondTransport.lean` | `twoSiteSectorProjection_absorbs_of_absorbs`, `twoSiteSectorProjection_supported_of_supported_of_absorbs` |
| `MPS/FundamentalTheorem/ProductAlgebra.lean` | `sameMPV_summed_blocks` |
| `MPS/FundamentalTheorem/Refinement/CodimTwoCompressedNormForm.lean` | `c2BlockDiagConj_finrank_ahat` |
| `MPS/MPDO/Vertical/VerticalCanonicalForm.lean` | `of_fin` |
| `MPS/MPU/Circuit/Gates/PositiveDefectRankGrowth.lean` | `targetRotation_mem_unitary` (private) |
| `MPS/MPU/DomainWall/DetectorCentralWindow.lean` | `physAct_comp_finCongr` |
| `MPS/MPU/DomainWall/DetectorGeometry.lean` | `rightOuterSum_self`, `rightOuterSum_succ` |
| `MPS/MPU/DomainWall/TruncatedWallCreation.lean` | `mul_evalWord_mul_res_mul_evalWord_eq_zero` (private) |
| `MPS/ParentHamiltonian/BlockGroundSpace/Sector/PeriodicBlockFamilyPresentation.lean` | `blockFamilyPresentation_reindexPhysical` |
| `MPS/ParentHamiltonian/Gap/Comparison/OpenRangeComparison.lean` | `sum_hamiltonian_restrict_parentChainInteraction_full_window` |
| `MPS/ParentHamiltonian/Stationary/GVBSBoundaryPresentation.lean` | `leftBondDensity_posSemidef` |
| `MPS/Preparation/BlockSum/OrthogonalBlockSum.lean` | `conjTranspose_physicalMatrix_approximatingTensor_mul` |
| `MPS/Transfer/Irreducible/Periodic.lean` | `isPeriodic_reindexPhysical_iff` |
| `MPS/Transfer/Primitivity/RectangularSpan.lean` | `exists_rectSpan_eq_range_of_isNormal` |
| `PEPS/Approximation/Frames/RankOneBlocks.lean` | `sourceCount_privateBra`, `effectCount_privateBra`, `sourceCount_privateKet`, `effectCount_privateKet`, `univSheetEquiv_symm_apply` |
| `PEPS/Approximation/Frames/TwoSheetRegisters.lean` | `newFrame₁_sheet`, `newFrame₂_sheet` |
| `PEPS/AreaLaw/Collar/Scales/Budgets.lean` | `eventually_le_natCast_rpow` |
| `PEPS/FundamentalTheorem/Cycle/VaryingChainOverlapWindow.lean` | `matReindex_mul_left` |
| `PEPS/FundamentalTheorem/Normal/NormalComparisonScalar.lean` | `regionBlockedWeight_empty`, `twoBlockScalarProportional_one_of_empty`, `twoBlockScalarProportional_one_of_univ` |
| `PEPS/Tensor/Network/VirtualInsertion.lean` | `localProjectorAt_idempotent` |
| `QCA/Automorphism/FiniteLocalRestriction.lean` | `quasiLocalObservable_transport_localRestriction` |
| `QCA/LocalAlgebra/BipartiteLocalAlgebra.lean` | `splitEquiv_snd_eq_iff_restrict_right`, `splitEquiv_snd_eq_iff_restrict_left` |
| `QCA/LocalAlgebra/LocalAlgebra.lean` | `restrict_trans`, `splitEquiv_snd_eq_iff_restrict_sdiff`, `splitEquiv_sdiff_snd_eq_iff_restrict` |
| `QCA/LocalAlgebra/SiteLocalAlgebra.lean` | `restrictConfig_trans`, `splitConfigEquiv_snd_eq_iff_restrict_sdiff`, `splitConfigEquiv_snd_eq_iff_restrict_right`, `splitConfigEquiv_snd_eq_iff_restrict_left` |

## Merged copies

A name on the left may be a Mathlib or QICLean declaration.

| Kept | Removed copies |
|------|----------------|
| `Fintype.sum_eq_single` | `sum_single_fr` (`FusionMultiBlockFrobeniusReciprocity`), `sum_single_rig` (`FusionMultiBlockOcneanuRigidity`), `sum_single_deriv` (`FusionMultiBlockPentagonDeriv`), `sum_single_wh` (`FusionMultiBlockWeightedHaar`) |
| `Kraus.evalWord_reindexPhysical` | `evalWord_reindexPhysical_eq` (`ActionStabilizerClassification`) |
| `assocInv_two_one_two` | `assocInv_two_one_two` (`CZXAnomalyClass`), `assocInv_two_one_two` (`Z3AnomalyClass`), `assocInv_two_one_two` (`AssociatorOrderTwo`) |
| `assocInv_two_two_two` | `assocInv_two_two_two` (`CZXAnomalyClass`), `assocInv_two_two_two` (`Z3AnomalyClass`), `assocInv_two_two_two` (`AssociatorOrderTwo`) |
| `card_cornerMarks_le` | `card_cornerMarks_le'` (`DyadicTreatedFrameDescriptions`) |
| `card_edgeMarks_le` | `card_edgeMarks_le'` (`DyadicTreatedFrameDescriptions`) |
| `cellMarks_subset_quarter_mesh` | `marks_subset_quarter_mesh` (`InitialRegionBoundaries`) |
| `clusterGaugeX` | `swapGL` (`GHZ`) |
| `commute_all_fin2_iff` | `commute_all_fin2_iff'` (`GaussProjectorCommutationTwoCounterexamples`) |
| `cyclicForwardSite_last` | `cyclicForwardSite_last'` (`PVBSMultiSpeciesPeriodicGap`) |
| `dotProduct_star_self_eq_zero` | `dot_star_self_eq_zero_iff` (`SquareOpenBoundaryDensity`) |
| `dot_re_eq_normSq` | `dot_re_eq_normSq_sr` (`SemiRegularTorusChargeBraid`) |
| `evalWord_intertwine_left` | `ab_evalWord_intertwine_left` (`MultiBlockActionBasisConvergence`), `mb_evalWord_intertwine_left` (`MultiBlockPointwiseSequenceStability`) |
| `evalWord_reindexPhysical` | `evalWord_reindexPhysical` (`LSymbolBlocking`) |
| `evalWord_sandwiched` | `ab_evalWord_sandwiched` (`MultiBlockActionBasisConvergence`), `mb_evalWord_sandwiched` (`MultiBlockPointwiseSequenceStability`) |
| `exists_isOpenMPS_norm_sub_le_of_prefix_bounds` | `strip_approximation_of_prefix_bounds` (`StripApproximation`) |
| `exists_subset_finiteChainRegion` | `exists_subset_finiteChainRegion` (`PeriodicTranslationAverage`) |
| `fib_sub` | `fib_sub_idx` (`FibonacciCoupledPentagonClassification`) |
| `fiberDiagMat` | `whFiberDiag` (`FusionMultiBlockWeakHopfCoproduct`), `whFiberDiag_one` (`FusionMultiBlockWeakHopfCoproduct`) |
| `finSuccFunEquiv` | `finSuccFunEquiv` (`JointMixedWeakHopfObstruction`) |
| `incident_ofAdj` | `incident_ofAdj_iff` (`TorusFluxVacuumDensity`) |
| `list_prod_sum_fin` | `list_prod_sum_fin'` (`ControlledZEdgeMPU`) |
| `mixedSectorProj_apply` | `mixedSectorProj_apply'` (`JointMixedWeakHopfAxioms`), `mixedSectorProj_entry` (`JointMixedWeakHopfOneSite`) |
| `mpo_mulVec_mpv_of_exact_action` | `ab_mpo_mulVec_mpv_of_exact_action` (`MultiBlockActionBasisConvergence`), `mb_mpo_mulVec_mpv_of_exact_action` (`MultiBlockPointwiseSequenceStability`) |
| `mul3_apply` | `mb_mul3_apply` (`MultiBlockFusionEndpointEmbedding`) |
| `mul_kronId_coordIncl_adj` | `mb_mul_kronId_coordIncl_adj` (`MultiBlockFusionEndpointEmbedding`) |
| `mul_star_norm_sq` | `mul_star_eq_norm_sq` (`PVBSMultiSpeciesEdgeGapBound`), `mul_star_norm_sq'` (`PVBSMultiSpeciesPeriodicExactGap`) |
| `norm_pvbsMultiExtPhase_eq_one` | `extE_norm_one'` (`PVBSMultiSpeciesEdgeSpinWave`) |
| `pauliX_literal` | `pauliX_eq` (`GHZClusterLSymbol`) |
| `posSemidef_pvbsMultiOpenInteraction_term` | `posSemidef_open_term` (`PVBSMultiSpeciesEdgeGapBound`) |
| `prod_erase_two` | `prod_erase_two'` (`PVBSMultiSpeciesEdgeSpinWave`) |
| `prod_interval_eq_prod_fin` | `prod_interval_eq_prod_fin_fc` (`PingPongFullChain`) |
| `relativeGauge_mul_blockDiagonal` | `relativeGauge_mul_blockDiagonal'` (`SplitUniqueness`) |
| `repS3FInt` | `repS3FSymbolNum` (`RepS3LocalOcneanuRigidity`) |
| `shorter_window_div_le` | `ff_shorter_window_div_le` (`FrustrationFreeFilter`) |
| `sigmaBlockDiag` | `whBlockDiag` (`FusionMultiBlockWeakHopfCoproduct`), `whBlockDiag_one` (`FusionMultiBlockWeakHopfCoproduct`) |
| `small_natCast_eq_iff` | `cast_eq` (`ThreePlaquetteGeometry`) |
| `sqrt_div_mul_self` | `sqrt_div_mul_self'` (`JointMixedWeakHopfWeightedAxioms`) |
| `submatrix_prod_finCongr_refl` | `submatrix_prod_finCongr_refl'` (`ControlledZSimpsConversePath`) |
| `sum_kronecker` | `sum_kronecker_right` (`SquareLatticeBoundaryRFPIsotropic`) |
| `sum_rectangular_sandwich_apply` | `sum_rectangular_sandwich_apply'` (`BlockMixedMPOFusion`) |
| `tendsto_act` | `ab_tendsto_act` (`MultiBlockActionBasisConvergence`), `mb_tendsto_act` (`MultiBlockPointwiseSequenceStability`) |
| `tendsto_matrix_entry` | `ab_tendsto_entry` (`MultiBlockActionBasisConvergence`), `mb_tendsto_entry` (`MultiBlockPointwiseSequenceStability`) |
| `tendsto_mul` | `ab_tendsto_mul` (`MultiBlockActionBasisConvergence`), `mb_tendsto_mul` (`MultiBlockPointwiseSequenceStability`) |
| `tendsto_tr` | `ab_tendsto_tr` (`MultiBlockActionBasisConvergence`), `mb_tendsto_tr` (`MultiBlockPointwiseSequenceStability`) |
| `toBlockActionData` | `toUnitBlock` (`AnomalyObstruction`) |
| `toBlockActionData_actV` | `toUnitBlock_actV` (`AnomalyObstruction`) |
| `toBlockActionData_fuseV` | `toUnitBlock_fuseV` (`AnomalyObstruction`) |
| `uncleTracePair` | `uncleTraceRight` (`UncleBoundaryIntersection`) |

## Stale references

About 650 mentions of files and modules that had been moved, merged or renamed, in docstrings,
paper-gap notes and guides, now name the present module, in TNLean or in QICLean; where the text
also names a declaration, that declaration is in the module named. Some 20 docstrings named a
theorem under a former name and were corrected. Historical records were left as they are: the
audits, the reorganization plans and the credit table of `README.md`.

Passages whose content was out of date were rewritten or removed:

- `CommonBlockedCyclicSectorConstruction.lean` listed as open the comparison of two arbitrary
  tensors, which is `fundamentalTheorem_equal_afterBlocking_unconditional`.
- Four modules on the PEPS Fundamental Theorem described the per-edge gauge of a blocked region
  as not yet formalized; it is `exists_regionEdgeGauge_of_blockingData`.
- `VerticalMapTransport.lean` described as missing a composition made in
  `VerticalSectorCoordinates.lean`.
- `IrreducibleDecomposition.lean`, `TPGauge.lean`, `FiniteLength.lean`,
  `IntersectionProperty.lean` and `WrappingWindow.lean` each described results on quantum
  Wielandt theory as inputs, although the proofs do not use them. One of the descriptions was
  false: strong irreducibility does not imply injectivity at length one.

## Headers and broad imports

- `BondPadding.lean`, `FundamentalTheoremGates.lean`, `FundamentalTheoremGatesBlocked.lean` and
  `FundamentalTheoremLetters.lean` in `TNLean/MPS/MPU/` had no copyright header, which the header
  linter reports as a warning. They now carry the header of the neighbouring files.
- `TNLean/PEPS/AreaLaw/Collar/Defs.lean` imported all of Mathlib and now imports the two modules
  it uses. `FiniteWordCompression.lean` no longer imports `Mathlib.Tactic`.

## Second pass

- **Copies.** 91 further declarations restated a lemma of the library or of Mathlib that the
  module already imported, under another name or as a private copy. Their uses now call the shared statement. Blueprint entries
  and paper-gap notes that cited a deleted copy cite the shared one, or drop the second citation.
- **Deprecated names.** Eleven were deleted: `blockTransferSum_blockTransferSum`,
  `baseMPO_hasBNTAlgebraTensorClause`, `wMat_mulVec_eigVecs`, `neighboringSupportInclusion_isometry`,
  `finThreeArrowEquiv`, `swapPairMatrix_sandwich_kronecker_self`,
  `bellPairChain_isTransferIdempotent_and_not_isPhysicalCID`, `not_crossing_rb_and_rc`,
  `not_crossing_rb_and_bc`, `not_crossing_rc_and_bc` and `coherentFrameOfRegions_isPartition`.
  The project keeps no deprecated aliases.
- **Options.** 324 lines in 103 files set `maxSynthPendingDepth 3`, `relaxedAutoImplicit false`
  or `linter.mathlibStandardSet true`, which the package configuration already does. 57 overrides
  of heartbeats, recursion depth, synthesis depth, transparency or the line-length linter in 48
  files were no longer needed. Each file was compiled without them.

## Kept although unused

- Counterexamples and the named endpoints of a development, among them
  `WeightedCounterexamples.lean`, the generalized valence-bond-state results,
  `actualFillScanRound_*`, and `thm_4_1_p_refinement_forward_witness`.
