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
- A fourth pass removed superseded and abandoned developments and about 140 unused hypotheses.
- A fifth pass removed second routes to theorems on closed chains and on the torus, and
  examples that refute constructions no longer used.
- A sixth pass states the fundamental theorems for sector decompositions once.
- A seventh pass does the same for block sums, parent Hamiltonians, quantum cellular automata,
  the area-law algorithms and state preparation, and removes from the blueprint the entries that
  QICLean's blueprint contains.
- Net change in Lean sources: 1,634 files, +25,494/−73,864 lines in the first six passes, and 695
  files, +7,979/−49,448 lines in the seventh: a reduction of 89,839 lines.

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
  tensors, which is `fundamentalTheorem_equal_afterBlocking`.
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

## Third pass

- **Copies.** 60 further declarations restated another one and are gone; nine shared statements
  replace them. The lemmas on neighbours in a cycle are in `Algebra/CyclicSuccessor.lean`, and
  the predicate that every query of a program satisfies a property, with its rules, is in
  `MPS/AreaLaw/QueryProgram/ForallQueries.lean`.
- **Cyclic invariance.** That the trace of a word product does not change when the word is rotated
  was proved five times, for tensors, operator tensors and one example. It is now
  `trace_evalWord_rotate` in `MPS/Tensor/Words/CyclicRotation.lean`, with the invariance of the
  matrix product vector; the statements on operator tensors follow from it.
- **Repeated markers.** 40 `**Scope restriction**` and `**Local fix**` paragraphs in 26 modules
  repeated the marker of their module docstring. One marker per restriction and module remains.
- **Placement.** `SquareLatticeConnectivity` moved from `PEPS/Approximation/Exact` to
  `PEPS/Graph/Region`: it states facts on the square lattice only.
- **Second names in QICLean.** Seven uses of a QICLean theorem under a second name now use the
  name that QICLean keeps, so that its next release can be taken without changing them. Both
  names exist in the pinned release.
- **Notes.** Four paper-gap notes repeated a note of QICLean in full:
  `gnvw12_support_algebra_star_closure`, `hastings05_cluster_part_trace_pairing`,
  `hastings07_schmidt_tail_constant` and `polypeps_nonempty_parties`. They are now pointers to it,
  and docstrings cite the published note.
- **Import cycles between directories.** The import check kept a list of directories whose
  subdirectories imported each other in a cycle. The list is gone, and a cycle is now an error in
  every directory. 48 modules moved to the directory whose notions they use, among them the
  homotopy of walks on the dual lattice to `PEPS/Graph/DualHomotopy`, the dual of a pre-bialgebra
  to `MPS/Operator/PreBialgebraDual`, and actions of matrix product operators to
  `MPS/Symmetry/MPOSymmetry/Action`. Some statements moved next to the notion they are about:
  `hamiltonian_parentRingInteraction_eq_of_groundSpace_eq` to `ParentInteraction/Transport.lean`
  and `exists_isOneRoundConversion_of_isPreparedInDepth` to `ShortChainPreparation.lean`.
- **Bibliographies.** Entries of the blueprint and of the paper-gap notes that no text cites are
  gone.
- **Files deleted.** `blueprint/src/print.pdf` was a build product. `blueprint/
  qiclean_split_residual.json` listed the cross-references left open by the extraction of QICLean,
  and nothing read it. `docs/one_definition_per_notion.md` was a plan whose steps are done; its
  outcome is the section "No dual systems" of `docs/many_body_circuit_architecture.md`.
- **Layer documents.** `docs/library_layers.md` carried module counts that no longer held and the
  history of the reorganization. It now describes the present directories and lists the
  declarations that still sit away from their layer. `docs/import_structure.md` was shortened in
  the same way. Names of declarations and modules that no longer exist were corrected in the
  glossary, the formalization notes and the contributor documents.

## Fourth pass

The dependency graph of the compiled declarations was searched for groups that no end result
uses. Each group below is an earlier route to a theorem that now has another proof, or a
conditional statement whose condition was never discharged and is no longer needed.

- **Edge blockings by covers.** The construction of the blocked regions around an edge from
  covers, margins and translated coordinates (`PEPS/Injectivity/Normal/NormalEdgeBlocking*`,
  `NormalEdgeComplementCover`) is replaced by the direct one. About 3,650 lines.
- **Endpoint vertices.** The first route to the PEPS Fundamental Theorem inverted the insertion
  at an endpoint of each edge. It was abandoned for the comparison of blocked regions, and no
  theorem uses it: `RegionInsertion/{BlockCoefficientTransfer, BlockEndpointInversion,
  IncidentMatrixForm, IncidentMatrixRealization, OutRegionEndpoint, Realization,
  RegionTransferMatrix, ResonateIdentity, ResonateReconcile, SpanningStep, ThreeBlockTransfer}`,
  `Injective/LocalGauge`, and the obstructions met on that route
  (`Injective/PhysicalToVirtualCounterexample`, `Torus/TorusRowColumnReductionObstruction`,
  `Torus/Window/{BondTransport, SingleBondPeeling, SingleCrossingObstruction}`). None of the
  obstructions refutes a claim of the source. Three notes on this route were condensed to its
  conclusion. About 10,900 lines.
- **Support algebras of blocked tensors.** The tower of support algebras under blocking and the
  phase-flip counterexample to one of its steps served no result on renormalization fixed
  points.
- **Lemma C.5 of arXiv:1606.00608.** The derivation of the rank-one property from additional
  assumptions, with the predicate `HasChiTracePowerForm`, is gone; the note
  `cpgsv17_pf_rank_one` of QICLean records the state of the lemma.
- **Unused hypotheses.** About 140 hypotheses that the proofs do not use were dropped. Where a
  theorem with a source label keeps such a hypothesis to match the source, it stays.
- **Window replacements in PEPS.** The replacement of the tensors in a window was defined twice;
  one definition remains. The periodic ground space of a torus has a shorter construction.
- **Cited names.** `scripts/blueprint_decls.py` looks for a cited name in the code only. A name
  that survives in a docstring no longer counts as declared.
- **Imports.** Modules that relied on an import of a deleted module now import what they use.

- **Phase classification and controlled-Z example.** Intermediate stages of the classification of
  matrix-product-operator symmetries, and of the controlled-Z example, that a later theorem
  replaces are gone.
- **Conditional class invariance.** Lemmas that assume the invariance they are named after, and the
  transport lemmas used only with them, are gone.
- **Block ground space.** The ground space of a block-diagonal parent Hamiltonian had two proofs.
  The one through boundary matrices (ten modules) is gone, with the note
  `pgvwc07_common_identity_coefficients`; the note `cpgsv21_block_diagonal_parent_ground_space`
  is condensed from 955 to 307 lines.
- **Appendix D.2 of arXiv:1606.00608.** The predicate `HasAppendixD2ParentCommutingHamiltonian` and
  the results conditional on it are gone; the commutation is proved without it.
- **Bulk of a projected entangled pair state.** The pointwise steps of the approximation in the
  bulk are gone; the uniform ones remain.
- **Theorems implied by a stronger one** are gone where the stronger theorem is in the library.

## Fifth pass

Theorems with two proofs keep the shorter or more general one, and examples that refute only a
construction that has since been replaced are gone.

- **Site-dependent chains.** The gauges of a site-dependent chain of normal tensors are unique up
  to scalars with product one. This is new, and it is stronger than the former statements for
  translation-invariant and constant chains, which are now corollaries. The combined-tensor
  proof of the chain theorem is gone, with the note
  `tnlean_algebraic_ft_same_state_combined_mpv_gap`; its published URL leads to
  `peps_normal_ft_section3_route`.
- **Single-block theorem.** It has a short proof from finitely many lengths: block, apply the
  theorem for injective tensors, and compare two consecutive lengths. The per-block restatements
  in `MPS/FundamentalTheorem/ProductAlgebra` and `MPS/Tensor/DirectSum/GaugeEquiv` are gone.
- **Theorem 3 on the torus.** It follows from the arc-window corollary; the separate proof
  through blocked rectangles is gone.
- **Examples.** Gone are the four-sector example `MPS/Examples/SpanningSectors` (the five-letter
  tensor shows the same with fewer sectors), `VerticalCoefficientPresentationCounterexample`,
  `CommutingBondTraceMatrixObstruction`, `SpinOneSchmidtObstruction`,
  `PositiveLinearExtensionCounterexample`, and the obstructions in
  `ConjugationRealCircuitObstruction` to the first conjugation path. None of them refutes a claim
  of a source.

## Sixth pass

The fundamental theorems for sector decompositions are stated once, over an arbitrary finite
alphabet, and each variant which another theorem implies is gone.

- **Non-periodic theorem.** The comparisons with normalized power sums, in unblocked periodic
  form, and through coordinates of the matched sectors followed from the theorem for bases of
  normal tensors. The theorems after blocking are `fundamentalTheorem_equal_afterBlocking` and
  `fundamentalTheorem_proportional_afterBlocking`, without the suffix `unconditional`.
- **Periodic theorem.** The variants with hypotheses on overlaps, the module for scalar
  Z-gauges, the intermediate blockwise and global Z-gauge theorems, and the specializations to
  irreducible form II are gone. The proportional theorems assume proportionality at large lengths
  only.
- **Gauge-phase equivalence.** Symmetry and transitivity are proved once.
- **Notes.** Nine notes on the non-periodic theorem were merged into
  `rmp_nonperiodic_bnt_comparison_inputs`, `cpsv16_fixed_block_cancellation` and
  `tnlean_bnt_ft_theorem_surface`; their published addresses lead there. The note on the periodic
  route was condensed from 1,066 to about 200 lines, the one on normalization from 658 to 110.
  Five entries on constructions internal to the project left `docs/counterexamples.md`.

## Seventh pass

One statement per result in the later chapters, and a blueprint without the entries that QICLean's
blueprint contains.

- **Block sums and vertical decompositions.** Block sums of normal tensors span simultaneously at
  an explicit length without any normalization, and linear independence, the matching of bases of
  normal tensors and both cases of the fundamental theorem hold with no gauge condition. The
  vertical canonical form and the fusion decomposition have one proof each, Theorem 4.14 of
  arXiv:1606.00608 is organized around matched vertical decompositions, and the gap theorems for
  block sums are in one module.
- **Gaps of parent Hamiltonians.** The conditional martingale reductions and the range-two theorem
  with constant 1/8 are gone in favour of the unconditional theorems, as are the copies for a
  single tensor and for periodic chains.
- **Quantum cellular automata.** The spin-chain copies of about 100 results on general lattices
  are gone, with seven modules that held only restatements.
- **Area-law algorithms.** The second formalization of the source length of Hastings, the copies
  for honest oracles, the versions with an unspecified degree and the conditional area law on the
  square grid are gone.
- **State preparation.** The first- and second-order error bounds for repeated overlapping blocks
  are one theorem for every rate `0 < γ < 2`.
- **Blueprint.** About 1,000 entries are gone: those for deleted declarations, about 470 that
  repeated an entry of QICLean's blueprint, now cited, and about 125 auxiliary results of QICLean
  that no entry used.
- **Notes.** Six notes were merged into others and sixteen condensed. For example,
  `lvv13_runtime_ground_energy` went from 2,245 to 411 lines,
  `mpu_canonical_form_full_support` from 1,572 to 534 and
  `rmp_peps_quantum_double_g_isometry` from 1,495 to 443. They keep the source statement, the
  mathematics of the deviation and the present scope, and leave the list of declarations to the
  blueprint. `docs/paper-gaps/README.md` is a complete index with one line per note.
- **Status remarks.** About 150 sentences in docstrings, notes and blueprint entries that called a
  result open or separate although another module proves it were corrected.
- **Finished plans.** `docs/many_body_circuit_architecture.md` and
  `docs/tensor_type_unification.md` were migration plans whose steps are done. They now describe
  the architecture that resulted, on 258 and 80 lines. The directory table of
  `docs/library_layers.md` matches the tree, and citations of files that moved or never existed
  were corrected.
- **Instances and notations.** About 300 local instances deriving one lower bound on a torus
  period from another are six shared ones, and 82 local copies of eight notations are scoped
  notations.
- Net change in Lean sources: 695 files, +7,979/−49,448 lines, a reduction of 41,469, and 80 fewer
  modules.

## Eighth pass

After the merge of main at `cac6d455`.

- **Left unused by main.** Three powers of a cube root of unity, a fact about `-1` in `ZMod`, and
  the long-middle degenerate-ground family, which its accuracy-parameterized version replaced.
- **Copies of QICLean statements.** The Chebyshev filter between nested spectral spaces had a
  second, identical statement here; the blueprint cites the QICLean theorem. Private copies of the
  scalar spectral-window budget, the trace of a reindexed matrix, Kronecker amplification of a
  product, a Kronecker product acting on a product vector and the reindexing of a Kronecker left
  factor now use the QICLean lemmas.
- **Shared within the library.** The adjoint of the complex image of an integer matrix is one
  lemma beside the image, in place of private copies in the AKLT and cluster examples.

## Ninth pass

After the merge of main at `d17a7ee5`, which pins QICLean at `7bde791f`.

- **Private copies of public lemmas.** In the even-rank conjugation classification, four private
  helpers were QICLean's `Matrix.det_mul_swap_eq`, `Matrix.det_mul_submatrix` and
  `Matrix.det_submatrix_mul` and Mathlib's `Matrix.map_mul`, restated for a product given entry by
  entry; the cut matrix of a placed operator is QICLean's
  `ManyBody.cutMatrix_place_mulVec`, which also proves the public `cutMatrix_localLift`.
- **Moved to where both users see them.** Three lemmas moved down to the module that defines
  what they are about, so that private copies in modules not importing their old home could go:
  the independence of directed transport from the adjacency proof
  (`regularDirectedTransport_eq_of_endpoints`, beside the definition), the injectivity of the
  cast to `ZMod n` below `n` (`small_natCast_eq_iff`, into the torus lattice graph; two copies in
  the CZX boundary modules), and the sums over two- and three-site configurations
  (`sum_cfg_two`, `sum_cfg_three`, beside `Cfg`; a private copy in the AKLT Hamiltonian and an
  inline one in the PVBS gap). The vanishing of all `2 × 2` minors as a bound on the rank
  (`finrank_range_le_one_of_two_minor`) moved into the rank-two compression module, where the
  two-row case is now a corollary of it instead of a second proof.
- **Hypotheses the proofs do not need.** Canonical form of an MPU survives attaching an ancilla
  and blocking without the instance hypotheses `[NeZero D]`, `[NeZero d]` and `[Nonempty α]`:
  bond dimension zero and an empty alphabet are handled inside the three theorems, so the private
  wrappers that did this in the balanced-ancilla module are gone. Four boundary lemmas of the CZX
  examples no longer carry `[NeZero height]` or `[NeZero width]`, which only the removed copies of
  the cast lemma had used.

## Kept although unused

- Counterexamples and the named endpoints of a development, among them
  `WeightedCounterexamples.lean`, the generalized valence-bond-state results,
  `actualFillScanRound_*`, and `thm_4_1_p_refinement_forward_witness`.
