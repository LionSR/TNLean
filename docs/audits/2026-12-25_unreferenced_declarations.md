# Unreferenced declarations, unused hypotheses and repeated statements

The references of every declaration were read from the compiled library. A declaration that no other
declaration, blueprint entry or note refers to is removed, unless it is a theorem stated in a
cited source or a step of the blueprint, in which case it is now cited there. The comparison of
`2026-12-25_direct_corollaries.md` was continued, and hypotheses and instance arguments that a proof
does not use are dropped.

## Without a use

| Removed declaration | Replacement |
|---------------------|-------------|
| `MPOTensor.BNTFusionIsometryFamily.blockedFusionAnalysis_mul_pairLetter`, `MPOTensor.BNTFusionIsometryFamily.pairLetter_mul_blockedFusionSynthesis` | none |
| `MPSTensor.GVBSData.map_bondStateDensity_eq_leftBondDensity_dualNormalization` | none |
| `TNLean.PEPS.blockedWeight_as_configSum` | none |
| `TNLean.PEPS.HoneycombFace.Site`, `TNLean.PEPS.HoneycombFace.graph`, `TNLean.PEPS.HoneycombFace.vertex`, `TNLean.PEPS.HoneycombFace.exterior`, `TNLean.PEPS.HoneycombFace.bond`, with two `Fact` instances | the faces of a general torus in `HoneycombHexFace.lean` and `HoneycombPlaquettePartition.lean` |
| `MPOTensor.IsPhysicalTraceIdempotent.blockOp`, `MPOTensor.IsSourceZCL.blockOp` | `MPOTensor.physTraceTransfer_blockOp` |
| `TNLean.PEPS.GaugeConsistencyConnectivityCounterexample.bondDim_eq` | holds by `rfl` |
| `MPOTensor.isSourceZCL_and_isSAL_of_isRFPViaTS_of_trace_ne_zero` | `MPOTensor.isSourceZCL_of_isRFPViaTS`, `MPOTensor.isSAL_of_isRFPViaTS_of_trace_ne_zero` |
| `MPSTensor.MultiBlockCompression.toNilpotentBiorthogonalReductions` | `MPSTensor.exists_multiplicityReductions_of_isNormal` |
| `MPSTensor.sameMPV_iff_gaugeEquiv_of_injective` | `MPSTensor.fundamentalTheorem_singleBlock` and `MPSTensor.GaugeEquiv.sameMPV` |
| `MPOTensor.GroupFamily.ActionData.exists_isReduction_fuseV` | `MPOTensor.GroupFamily.BlockActionData.exists_isReduction_fuseV` |
| `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.neighborIndex_nonempty_of_mul_ne_zero` | `MPOTensor.PhysicalSectorFactorization.neighborIndex_nonempty` |

## The quantum Wielandt bounds

The one-step bounds are statements about a Kraus family and are proved in QICLean. TNLean keeps
their consequences for the index of a normal tensor. The noninvertibility of the letter with a
nonzero eigenvalue is no longer assumed.

| Removed declaration | Replacement |
|---------------------|-------------|
| `MPSTensor.iIndex_le_sq_of_mem_wordSpan_one_of_noninvertible_eigenvector`, `MPSTensor.iIndex_le_sq_of_noninvertible_eigenvector` | `MPSTensor.iIndex_le_sq_of_mem_wordSpan_one_of_nonzero_eigenvalue` |
| `MPSTensor.iIndex_le_of_isNormal_of_isUnit` | `MPSTensor.iIndex_le_of_mem_wordSpan_one_of_isUnit` |
| `MPSTensor.wordSpan_eq_top_of_isNormal_of_mem_wordSpan_one_of_isUnit` | `Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit` |
| `MPSTensor.wordSpan_eq_top_of_isNormal_of_mem_wordSpan_one_of_noninvertible_eigenvector`, `MPSTensor.wordSpan_eq_top_of_isNormal_of_noninvertible_eigenvector` | `Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue` |
| `MPSTensor.isNormal_oneStepAugment_of_mem_wordSpan_one`, `MPSTensor.krausRank_oneStepAugment` | `Kraus.wordSpan_oneStepAugment_eq` |
| `MPSTensor.vecMulVec_eigenvector_exact_wordSpan` | `Kraus.vecMulVec_eigenvector_mem_wordSpan_of_isNormal` |
| `MPSTensor.eigenvector_spreading` | `Kraus.eigenvector_spreading_of_cumulativeSpan_eq_top`, `Kraus.vectorSpreadSpan_eq_top_of_isNormal_of_eigenvector` |
| `MPSTensor.cumulativeSpan_eq_top_of_isNormal`, `MPSTensor.cumulativeSpan_eq_top_of_isNormal_sharp` | `Kraus.cumulativeSpan_eq_top_of_wordSpan_eq_top_sharp` |
| `MPSTensor.wielandt_blocked_assembly`, `MPSTensor.wielandt_lemma2b` | none; the conclusion was the definition of normality |

## Statements that repeat another one

| Removed declaration | Replacement |
|---------------------|-------------|
| `MPSTensor.trace_mixedMapLM_rect_pow_eq_mpvOverlap` | `MPSTensor.trace_mixedMapLM_pow_eq_mpvOverlap`, now for two bond dimensions |
| `MPSTensor.mpv_of_dim_one` | `MPSTensor.mpv_apply_of_bondOne`, now for every length |
| `MPSTensor.pairProductState_norm_sq`, `MPSTensor.pairFamilyState_norm_sq` | `MPSTensor.pairProductState_inner`, `MPSTensor.pairFamilyState_inner` at equal pairs |
| `MPSTensor.complexOfGolden_apply`, `MPSTensor.complexOfGolden_mul`, `MPSTensor.complexOfGolden_one`, `MPSTensor.complexOfGolden_zero` | `Matrix.complexOfRing_apply`, `Matrix.complexOfRing_mul`, `Matrix.complexOfRing_one`, `Matrix.complexOfRing_zero` (QICLean) |
| `MPSTensor.complexOfZsqrt2_apply`, `MPSTensor.complexOfZsqrt2_mul`, `MPSTensor.complexOfZsqrt2_smul` | `Matrix.complexOfRing_apply`, `Matrix.complexOfRing_mul`, `Matrix.complexOfRing_smul` (QICLean) |
| `MPSTensor.mulTensor_complexOfGolden` | `MPSTensor.mulTensor_complexOfRing` |
| `MPOTensor.sal_implies_eta_structure` | `Matrix.hayashi_ssa_equality_characterization_forward` (QICLean) |
| `MPOTensor.blockOp_czTensor_two_apply` | `MPTensor.blockOp_two_apply` |
| `MPOTensor.injective_vecCons_two` | `Matrix.injective_pair_iff_ne` (Mathlib) |
| `MPSPreparation.norm_toLp_eq_one` | `EuclideanSpace.norm_toLp_eq_one_of_star_dotProduct` (QICLean) |
| `MPSTensor.trace_fromBlocks_diag` | `Matrix.trace_fromBlocks` (Mathlib) |
| `TNLean.MPS.LSymbolBlocking.actTensor_blockOp_block`, `TNLean.MPS.LSymbolBlocking.mulTensor_blockOp` | `MPOTensor.blockOp_actTensor`, `MPOTensor.blockOp_mulTensor` |
| `TNLean.MPS.LSymbolSpectralReduction.gl_inv_mul`, `TNLean.MPS.LSymbolSpectralReduction.gl_mul_inv` | `Units.inv_mul`, `Units.mul_inv` (Mathlib) |
| `TNLean.Network.DependentBondNetwork.prod_incident_eq_prod_endpoint` | `Fintype.prod_fiberwise` (Mathlib) |
| `TNLean.Network.WholeGroup.mem_compl_disjoint` | `Finset.notMem_compl` (Mathlib) |
| `TNLean.Network.WholeGroup.norm_toEuclideanLin_le_of_isProj` | `Entropy.norm_toEuclideanLin_le_of_proj` (QICLean) |
| `TNLean.PEPS.zmod2_eq_zero_or_one` | `Hypercube.zmod_two_eq_zero_or_one` (QICLean) |
| `ControlledZGauging.list_prod_sum_fin` | `List.prod_ofFn_sum` (QICLean) |
| `ControlledZGauging.zmod2Sq_mul_comm` | `mul_comm` (Mathlib) |
| `MPSTensor.complexOfEisenstein_apply`, `MPSTensor.complexOfEisenstein_mul`, `MPSTensor.complexOfEisenstein_one`, `MPSTensor.complexOfEisenstein_zero`, `MPSTensor.complexOfEisenstein_sub`, `MPSTensor.complexOfEisenstein_smul`, `MPSTensor.complexOfEisenstein_transpose`, `MPSTensor.complexOfEisenstein_submatrix`, `MPSTensor.complexOfEisenstein_ne_zero`, `MPSTensor.complexOfEisenstein_blockDiagonal'` | the lemmas `Matrix.complexOfRing_apply`, …, `Matrix.complexOfRing_blockDiagonal'` of the same names (QICLean) |
| `MPSTensor.sitewiseEqMatrix_complexOfEisenstein` | `MPSTensor.sitewiseEqMatrix_map` |
| `MPSTensor.isNBlkInjective_of_scaled_single` | `MPSTensor.isNBlkInjective_of_complexOfRing_smul_single` |
| `MPSTensor.right_intertwiner_eq_zero_of_eisenstein`, `MPSTensor.left_intertwiner_eq_zero_of_eisenstein` | `MPSTensor.right_intertwiner_eq_zero_of_ringCertificate`, `MPSTensor.left_intertwiner_eq_zero_of_ringCertificate` |
| `MPOTensor.mpo_braRightMul_piKronecker` | `MPOTensor.mpo_braRightMul`, now for every physical alphabet |
| `MPOTensor.parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep` | the statement for site-dependent boundaries now carries the name `MPOTensor.parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible`; the special case is removed |
| `MPOTensor.IsMPUCanonicalFormII.exists_twoSiteStandardFormData_sourceFactorsOf` | `MPOTensor.IsMPUCanonicalFormII.exists_twoSiteStandardFormData_sourceFactors` |
| `MPOTensor.blockOp_two_mapStar` | `MPOTensor.mapStar_blockOp` |
| `MPOTensor.conjTranspose_map_star` | `Matrix.map_star_conjTranspose_eq_transpose` (QICLean) |
| `MPSTensor.starProjection_map_groundSpace_three_blockTensor_conj` | `MPSTensor.starProjection_map_groundSpace_blockTensor_conj` |
| `MPSPreparation.pow_mem_supportedOperators` | `pow_mem` (Mathlib) |
| `Matrix.conjTranspose_mul_eq_zero_of_isometry_of_sum_eq_one` | `Matrix.conjTranspose_mul_eq_zero_of_sum_eq_one` |
| `Matrix.exists_units_mul_eq_diag11_rect` | `Matrix.exists_units_mul_eq_diag_rect` |
| `MultiBlockExamples.SharpnessOneBlock.evalWord_replicate` | `Kraus.evalWord_replicate` (QICLean) |
| `KWExample.siteZ_eq_hadamard_conj` | `KWExample.hadamard_mul_siteX_mul_hadamard` |
| `Z3Clock.norm_phaseChar` | `AddChar.norm_apply` (Mathlib) |
| `MPOTensor.FiniteGroupDetector.ofFn_fin_snoc` | `List.ofFn_snoc` (QICLean) |
| `SpinSystem.card_regionConfig` | `ManyBody.card_regionConfig` (QICLean) |
| `SpinChain.regionSumset_mono`, `SpinChain.regionSumset_mono_left`, `SpinChain.regionSumset_mono_right` | `Finset.add_subset_add`, `Finset.add_subset_add_right`, `Finset.add_subset_add_left` (Mathlib) |
| `SpinChain.norm_quasiLocalBlocking` | `StarAlgEquiv.norm_map` (Mathlib) |
| `MPOTensor.equiv_toMatrix_map_star` | `PEquiv.map_toMatrix` (Mathlib) |
| `MPSTensor.reindexBondMatrix_self` | `MPSTensor.reindexBondMatrix_rfl` |
| `MPSPreparation.inner_blockMatVector_chainState_normalize` | `MPSPreparation.inner_blockMatVector_normalizedChainState` |
| `MPOTensor.mpo_parityNegativeIdentityTensor_three_ne` | `MPOTensor.mpo_parityNegativeIdentityTensor_ne_of_odd` |
