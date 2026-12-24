# Audit: digestion of the matrix-product examples

**Date:** 2026-12-24
**Scope:** `TNLean/MPS/Examples/` except `ControlledZ/`, and the compression constructors and
density-operator lemmas these examples use

## Summary

Examples that proved an instance of a general theorem by a table or by an explicit construction
now quote the theorem. The statements of the surviving theorems were compared with the previous
ones: none gained a hypothesis. Those that changed concern the one-species PVBS model, now at a
complex parameter instead of a nonnegative real one, or are the same assertion written differently.

## General lemmas added

- `MPOTensor.isRFPViaTS_of_physClose2_eq_conj` and `MPOTensor.isRFPViaTS_of_physClose2_eq_mul`:
  a tensor whose two-site operator is its one-site operator with a density operator inserted, up
  to a permutation of factors and a unitary, is a renormalization fixed point.
- `MPSTensor.IsBiorthogonalDecomposition.inv_smul_smul`: rescaling the fusion maps and
  inversely rescaling the splitting maps preserves a biorthogonal decomposition.
- `aklt_transferMap_apply`: the entries of the AKLT transfer map, from which its fixed point and
  its three Pauli eigenvectors are read off.
- `TNLean/MPS/Tensor/Graded.lean`: the theory of `ℤ₂`-graded tensors (parity, Koszul signs,
  graded irreducibility and injectivity, the graded tensor product), which was part of the
  Kitaev-chain example. `MPSTensor.zmod2_cases`, `MPSTensor.paritySign_add`,
  `MPSTensor.parityPow_add` and `MPSTensor.gradedTensorProd_eq_kronecker` are public there
  because the example uses them.

## Replacements

- **Fibonacci, Kramers–Wannier, CZX, CZY.** Letter-by-letter tables of the stacked, gauged and
  conjugated tensors are replaced by `MultiBlockCompression.ofFusionTensors` or by a basis adapted
  to a flag. For the Kramers–Wannier square, `kwSquareLeft s` and `kwSquareRight s` (with
  `kwSquareLeftInt`, `kwSquareRightInt`, `kwSquare_left_eq`, `kwSquare_right_eq`,
  `kwSquare_mul_right`, `left_mul_kwSquare`, `kwSquareLeft_mul_right`) replace the separate
  families for the two channels.
- **Z3.** The four fusion compressions are built from bases adapted to the flags, with positions
  `pairPos` and `scalarPos`.
- **Ising.** The fusion rules and the weighted product follow from fusion tensors.
  `isingThreeSplitCompression` replaces `isingThreeCompression`.
- **Compression constructors.** These had no use left; every instance goes through
  `ofFusionTensors`, `ofRingFlag`, or `ofEq`/`ofConjInt`.
- **Dimer and `NormalizedRFP`.** The renormalization fixed-point property is obtained from
  `MPOTensor.isRFPViaTS_of_physClose2_eq_conj` or `MPOTensor.isRFPViaTS_of_physClose2_eq_mul`
  (module `MPS/Operator/DensityOperator/RFPBondInsertion`): two sites are one site with a density
  operator inserted, up to a permutation of the factors and a unitary. The explicit Kraus families
  of the refining and coarsening channels are gone. Replacements: `physClose2_R_apply`,
  `cellInsertionEquiv`, `twoSiteUnitary`, `physClose2_T_eq_conj`, `sigmaDimer_physClose2`,
  `paritySplitEquiv`, `physClose2_Mhat`.
- **PVBS.** The one-species model is treated once, at a complex parameter. Names containing
  `pvbs_complex` lose the word `complex`; the critical modes are the cases `λ` of modulus one of
  `…_pvbs_oneMagnon` and `…_pvbs_fourierMode`; the open-chain gap criterion is
  `…_parentChainInteraction_pvbs_iff`; the two-site term is
  `toEuclideanLin_parentRingInteraction_term_pvbs_apply`.
- **Weyl.** One reachability lemma (`exists_word_of_isReached`, `exists_config_of_isReached`,
  `exists_overlap_charge_bridge`) replaces the cases of lengths six to nine;
  `groundSpace_intersection_threeLetterTensor` replaces the three intersection theorems.

## Repeated proofs merged inside the examples

- `blockedStandardFormOfSourceFactors` moved to `Shift/ShiftStandardForms`; the blocked standard
  forms of the second and third shift families instantiate it.
- `pvbsMultiWeight_adjacent_swap` had two private copies.
- The Fibonacci fusion and action maps in the standard gauge are rescalings of the original
  ones; six tables checking them again were removed.
- Graded-injective tensors are graded-irreducible because `(1 - P) M P = 0` for every `M` forces
  `P = 0` or `P = 1`; in the odd case this follows from symmetrizing `M` over the odd matrix and
  over the parity. The entrywise computation with matrix units was removed.
- The exact gaps of the open Kitaev chain and of the periodic Ising ring are read off from the
  diagonal form by `ManyBody.isGapped_diagonal_iff`; the bound above the kernel follows from
  `ManyBody.IsGapped.mul_norm_sq_le_re_inner`. The lower bound on the spectrum of the cluster
  Hamiltonian follows from its list of eigenvalues.
- The sign of the exchange of two factors follows from `Equiv.Perm.sign_of_pow_two_eq_one`.

## Scope restrictions

Markers whose restriction no longer holds, or which described the choice of model rather than a
restriction of a source theorem, were removed from: `Shift/ShiftIndex`, `Shift/ShiftBlockedIndex`,
`PVBS/WStateCanonicalBound`, `Dimer/RescalingStableLengthDependentRFP`,
`Dimer/RescalingStableChiUniformity`, `BinaryCycle/BinarySupport`, `BinaryCycle/Ambient`,
`CorrelatedFlip/FlipWeights`, `CorrelatedFlip/EntropyArithmetic`, `AKLT/AKLTSpinSectors`,
`AKLT/AKLTOpenPolynomialHamiltonian`, `AKLT/AKLTPolynomialHamiltonian`,
`Fibonacci/FibonacciNIMRepDecomposition`, `Fibonacci/FibonacciGoldenChain`.

## Examined and kept

- The sixteen condensation blocks of `Z2Z2/`: the choice recorded in
  `2026-10-29_condensation_pair_certificates.md` stands.
- `CaseIIAbsorptionCounterexample.ambient_isRFPViaTS` inserts a different state in each sector,
  so the insertion lemma does not apply.
- `NonCartesianSectors`: three theorems repeat the same conjunction of standing hypotheses. A
  structure would shorten them but change the form of the statements.
- The two long gap proofs of `PVBS/PVBSMultiSpeciesOpenGap` are not duplicates: the second allows
  vanishing parameters and reduces to the first.

## Removed public declarations

Grouped by the module that contained them.

- `CZX/CZXPlusIdentity`: `czxPlusIdentityInt`, `czxPlusIdentity_eq`, `plusGauge_mul_inv`,
  `plusGaugeInv_mul`, `plusGaugeComplex_mul_inv`, `plusGaugeComplex_inv_mul`, `plusOrd`,
  `plusOffset`, `plusCoordNat`, `plusCoordNat_lt`, `plusTau`, `plusGauge`, `plusConjInt`,
  `czxPlusIdentity_conj_int`, `czxPlusIdentity_conjMatrix`.
- `CZX/CZXSquare`: `czxSquareGauge_mul_inv`, `czxSquareGaugeInv_mul`,
  `czxSquareGaugeComplex_mul_inv`, `czxSquareGaugeComplex_inv_mul`, `czxSquareOrd`,
  `czxSquareTau`, `czxSquareGauge`, `czxSquareConjInt`, `czxSquare_conj_int`,
  `czxSquare_conjMatrix`.
- `CZY/CZYReduced`: `czyReducedOrd`, `czyReducedTau`, `czyReducedGauge`, `czyReduced_conjMatrix`.
- `CZY/CZYSquare`: `czySquareGauge_mul_inv`, `czySquareGaugeInv_mul`, `czySquareGauge`,
  `czySquareConjInt`, `czySquare_conj_int`, `czySquare_conjMatrix`.
- `Compression/ExplicitGauge`: `remainder_ofRing`, `ofRingBlockDiagonal`,
  `remainder_ofRingBlockDiagonal`, `oneSlot_card`, `unitOrd`, `unitCoord`.
- `Dimer/RescalingStableLengthDependentRFP`: `bondEquiv_symm_val`, `bondEquiv_val`.
- `Dimer/RescalingStableLengthDependentRFPViaTS`: `combine`, `bondBit1_combine`,
  `bondBit2_combine`, `physClose1_R_entry`, `physClose2_R_entry`, `eigVecs`, `eigVals`,
  `eigVecs_sq_sum`, `gated_combine_fiber_sum`, `eigVals_pos`, `refineAmp`, `refineAmp_sq`,
  `refineKraus`, `refineMap`, `refineAmp_star`, `eigVecs_star`, `refineKraus_apply_conj_mul`,
  `refineAmp_sq_sum`, `refineKraus_resolution`, `refineMap_isChannel`,
  `wMat_eigen_reconstruction`, `refineMap_physClose1`, `coarseAmp`, `coarseAmp_sq`,
  `coarseKrausGated`, `coarseKrausUngated`, `coarseMap`, `eq_of_bondBit1_bondBit2`,
  `eigVecs_sq_sum'`, `fin2_eq_of_ne_ne`, `eq_of_ungated_combine_bondBit2`, `coarseAmp_star`,
  `bondBit2_ne_of_isBondMatchedPair_combine_eq`, `eigVecs_orthogonal'`, `coarseKraus_resolution`,
  `coarseMap_isChannel`, `coarseMap_physClose2`.
- `Dimer/TwistedDimerBondRFP`: `sigmaDimerRefine`, `sigmaDimerCoarse`,
  `sigmaDimerRefine_physClose1`, `sigmaDimerRefine_isChannel`, `sigmaDimerCoarse_isChannel`,
  `sigmaDimerCoarse_refine`, `sigmaDimerCoarse_physClose2`.
- `Dimer/TwistedDimerRefine`: `eq_of_bits`, `sum_fin_eight`, `one_site_fiber_sum`,
  `left_fiber_sum`, `right_fiber_sum`, `pair_fiber_sum`, `physClose1_T_bits`, `refineAmp`,
  `refineAmp_sq`, `tau_mul_self`, `refineAmp_tau_sum`, `refineAmp_Cmat_sum`, `IsRefineSupported`,
  `isRefineSupported_iff_col`, `refineKraus`, `refineMap`, `refineKraus_star`,
  `refineKraus_col_sum`, `refineKraus_row_sum`, `refineKraus_resolution`, `refineMap_isChannel`,
  `sum_flag_selector`, `refineKraus_conj_term`, `refineMap_physClose1`.
- `Dimer/TwistedDimerViaTS`: `bondVec`, `bondShift`, `bondVec_completeness`, `coarseWeight`,
  `coarseWeight_sum`, `physClose2_T_fiber`, `IsCoarseSupported`, `coarseKraus`, `coarseMap`,
  `coarseKraus_star`, `coarseKraus_row_sum`, `coarseKraus_res_term`, `sum_bond_selector`,
  `coarseKraus_resolution`, `coarseMap_isChannel`, `coarseKraus_conj_term`,
  `coarseMap_physClose2`.
- `Fibonacci/Fibonacci`: `fibStackGolden`, `mulGoldenTensor_eq_fibStackGolden`, `fibStack_eq`,
  `fibGaugeInvGolden`, `fibGaugeGolden`, `fibGauge_mul_inv`, `fibGaugeInv_mul`, `fibOrd`,
  `fibOffset`, `fibCoordNat`, `fibCoordNat_lt`, `fibCoord`, `fibConjGolden`,
  `fibStack_mul_gaugeInv`.
- `Fibonacci/FibonacciAction`: `fibUnitAllTauGolden`, `fibUnitAllTau_eq`,
  `fibUnitAllTauGaugeInvGolden`, `fibUnitAllTauGaugeGolden`, `fibUnitAllTauGauge_mul_inv`,
  `fibUnitAllTauGaugeInv_mul`, `fibUnitAllTauConjGolden`, `fibUnitAllTau_mul_gaugeInv`,
  `fibActAllTauGolden`, `fibActAllTau_eq`, `fibActAllTauGaugeInvGolden`,
  `fibActAllTauGaugeGolden`, `fibActAllTauGauge_mul_inv`, `fibActAllTauGaugeInv_mul`,
  `fibActAllTauConjGolden`, `fibActAllTau_mul_gaugeInv`, `fibActChainGolden`, `fibActChain_eq`,
  `fibNimOrd`, `fibNimOffset`, `fibNimCoordNat`, `fibNimCoordNat_lt`, `fibNimCoord`,
  `fibActChainGaugeInvGolden`, `fibActChainGaugeGolden`, `fibActChainGauge_mul_inv`,
  `fibActChainGaugeInv_mul`, `fibActChainConjGolden`, `fibActChain_mul_gaugeInv`.
- `Fibonacci/FibonacciStringNetFusion`: `fibTauTauFullStackGolden`, `fibTauTauFullConjGolden`,
  `fibTauTauEdgeOneStackGolden`, `fibTauTauFullStack_eq`, `fibTauTauFullStack_mul_gaugeInv`.
- `Fibonacci/FibonacciStringNetUnit`: `fibConjFull`, `fibConjFull_mul_eq`,
  `mulTensorR_fibEdgeGraded`, `fibOneOneEdgeOneConjGolden`, `fibOneTauEdgeOneConjGolden`,
  `fibTauOneEdgeOneConjGolden`, `fibTauTauEdgeOneConjGolden`, `fibOneOneFullStackGolden`,
  `fibOneOneFullConjGolden`, `fibOneOneEdgeOneStackGolden`, `fibOneOneFullStack_eq`,
  `fibOneOneFullStack_mul_gaugeInv`, `fibOneTauFullStackGolden`, `fibOneTauFullConjGolden`,
  `fibOneTauEdgeOneStackGolden`, `fibOneTauFullStack_eq`, `fibOneTauFullStack_mul_gaugeInv`,
  `fibTauOneFullStackGolden`, `fibTauOneFullConjGolden`, `fibTauOneEdgeOneStackGolden`,
  `fibTauOneFullStack_eq`, `fibTauOneFullStack_mul_gaugeInv`.
- `Fibonacci/FibonacciUnit`: `fibOneOneStackGolden`, `mulGoldenTensor_eq_fibOneOneStackGolden`,
  `fibOneOneStack_eq`, `fibOneOneGaugeInvGolden`, `fibOneOneGaugeGolden`,
  `fibOneOneGauge_mul_inv`, `fibOneOneGaugeInv_mul`, `fibOneOneConjGolden`,
  `fibOneOneStack_mul_gaugeInv`, `fibOneOne_remainder_eq_zero`, `fibOneTauStackGolden`,
  `mulGoldenTensor_eq_fibOneTauStackGolden`, `fibOneTauStack_eq`, `fibOneTauGaugeInvGolden`,
  `fibOneTauGaugeGolden`, `fibOneTauGauge_mul_inv`, `fibOneTauGaugeInv_mul`,
  `fibOneTauConjGolden`, `fibOneTauStack_mul_gaugeInv`, `fibOneTau_remainder_eq_zero`,
  `fibTauOneStackGolden`, `mulGoldenTensor_eq_fibTauOneStackGolden`, `fibTauOneStack_eq`,
  `fibTauOneGaugeInvGolden`, `fibTauOneGaugeGolden`, `fibTauOneGauge_mul_inv`,
  `fibTauOneGaugeInv_mul`, `fibTauOneConjGolden`, `fibTauOneStack_mul_gaugeInv`,
  `fibTauOne_remainder_eq_zero`.
- `IdentityPlusZString/NormalizedRFP`: `pairParity`, `coarseKraus`, `refinementAmplitude`,
  `refineKraus`, `coarseMap`, `refineMap`, `coarseMap_isChannel`, `refineMap_isChannel`,
  `coarseMap_physClose2`, `refineMap_physClose1`.
- `Ising/IsingFusionAlgebra`: `isingOneNext`, `isingPsiNext`, `isingSigmaNext`,
  `isingOneNext_nodup`, `isingPsiNext_nodup`, `isingSigmaNext_nodup`, `isingOneCoef_eq_zero`,
  `isingPsiCoef_eq_zero`, `isingSigmaCoef_eq_zero`, `isingConj_of_rho_eq`,
  `isingFusion_of_signedPerm`, `signedPerm_stackedLetter_eq`, `isingGaugeOneOneZ`,
  `isingGaugePsiPsiZ`, `isingGaugeOneSigmaZ`, `isingGaugeSigmaOneZ`, `isingSignPsiSigma`,
  `isingGaugePsiSigmaZ`, `isingSignSigmaPsi`, `isingGaugeSigmaPsiZ`.
- `Ising/IsingFusionAlgebraSigma`: `isingSigmaSigmaCol`, `isingSigmaSigmaCol'`,
  `isingSigmaSigmaCoef`, `isingSigmaSigmaCoef'`, `isingGaugeSigmaSigmaZ`, `isingOnePsiZ`,
  `isingGaugeSigmaSigmaZ_mul_transpose`, `isingGaugeSigmaSigmaZ_transpose`,
  `isingGaugeSigmaSigmaZ_transpose_mul`, `isingOnePsiZ_eq_zero_of_rho_ne`, `isingSigmaSigma_conj`,
  `complexOfZsqrt2_isingOnePsiZ`.
- `Ising/IsingGauge`: `signedPermMatrix`, `signedPermMatrix_mul_mul_transpose`,
  `signedPermMatrix_mul_transpose`, `signedPermMatrix_transpose_mul`, `twoTermMatrix`,
  `twoTermMatrix_mul_mul_transpose`, `isingBondObjectZ`, `isingBondObject_eq`, `isingPerm`,
  `isingSign`, `isingGaugeZ`, `isingGaugeZ_mul_transpose`, `isingGaugeZ_transpose_mul`,
  `isingGaugeComplex_mul_transpose`, `isingGaugeComplex_transpose_mul`, `isingSlots`,
  `isingBlockDim`, `zsqrt2ToComplex_isingWeightsZ`, `isingOrd`, `isingOffset`, `isingCoordNat`,
  `isingCoordNat_lt`, `isingTau`, `isingGauge`, `isingBlockZ`, `isingBlockZ_zero`, `stackSector`,
  `thetaTwoZ_eq_zero_of_rho_ne`, `stack_eq_sector`, `stack_eq_zero_of_rho_ne`, `conjSector`.
- `Ising/IsingLetterBlockwise`: `isingPsiPartner`, `isingOneZ_eq_zero_of_ne`,
  `isingPsiZ_eq_zero_of_ne`, `isingRho_isingPsiPartner`, `blockwiseEntry`, `stackBlockwise`,
  `stackSector_eq_stackBlockwise`, `conjBlockwise`, `conjSector_eq_conjBlockwise`,
  `conjBlockwise_eq_blockDiagonal`, `conjSector_eq_blockDiagonal_of_rho_zero`,
  `conjSector_eq_blockDiagonal_of_rho_one`.
- `Ising/IsingSectorAction`: `sectorSlots`, `sectorBlockDim`, `zsqrt2ToComplex_sectorWeightsZ`,
  `sectorOrd`, `sectorCoord`, `sectorTau`, `sectorGauge`, `conjMatrix_sectorGauge`,
  `sectorBlockZ`, `sectorAction_conjMatrix`.
- `Ising/IsingThreeObjectGauge`: `sumStackEquiv`, `threeGaugeMatrix`, `threeGaugeMatrixInv`,
  `threeBlockCoord`, `threeBlockEquiv`, `threeBlockZ`, `threeOrd`, `threeGauge`, `threeTargetZ`.
- `Ising/IsingThreeObjectTwist`: `isingBondObjectThree_compression_exists`,
  `isingThreeCompression`.
- `Ising/IsingWeightedTwist`: `conjSector_eq_blockDiagonal_of_rho_two_of_lt`,
  `conjSector_eq_blockDiagonal_of_rho_two_of_le`, `isingGaugeZ_conj`,
  `isingBondObject_conjMatrix`.
- `Ising/Zsqrt2OperatorFusion`: `mulTensorR_of_eq_smul_single`,
  `mul_sum_smul_single_mul_transpose`, `mul_mulTensorR_mul_transpose_eq_list`,
  `mulTensorR_eq_zero_of_ne`, `padZsqrt2`, `complexOfZsqrt2_padZsqrt2`, `padZsqrt2_smul_single`,
  `mpo_mul_eq_of_zsqrt2_conj`.
- `KramersWannier/KramersWannier`: `kwSquareInt`, `kwSquare_eq`, `kwSquareGaugeInt`,
  `kwSquareGaugeInvInt`, `kwSquareGauge_mul_inv_int`, `kwSquareGaugeInv_mul_int`,
  `kwSquareGaugeMat`, `kwSquareGaugeInvMat`, `kwSquareGaugeMat_mul_inv`,
  `kwSquareGaugeInvMat_mul`, `kwSquareOrd`, `kwSquareOffset`, `kwSquareCoordNat`,
  `kwSquareCoordNat_lt`, `kwSquareTau`, `kwSquareGauge`, `kwSquareConjRawInt`,
  `kwSquareConj_raw_int`, `kwSquareConjInt`, `kwSquareConjRawInt_eq_two_smul`,
  `kwSquare_conjTarget`, `kwSquare_conjMatrix`, `kwSquareLeft0Int`, `kwSquareLeft1Int`,
  `kwSquareRight0Int`, `kwSquareRight1Int`, `kwSquareLeft0`, `kwSquareLeft1`, `kwSquareRight0`,
  `kwSquareRight1`, `kwSquareLeft0_eq`, `kwSquareLeft1_eq`, `kwSquareRight0_eq`,
  `kwSquareRight1_eq`, `kwSquare_mul_right0_eq`, `kwSquare_mul_right1_eq`,
  `left0_mul_kwSquare_eq`, `left1_mul_kwSquare_eq`, `kwSquareLeft0_mul_right0`,
  `kwSquareLeft1_mul_right1`.
- `KramersWannier/KramersWannierAction`: `kwPlusInt`, `plusOrd`, `plusTau`, `plusG`, `plusGinv`,
  `plusGaugeInt_sq`, `plusG_mul_plusGinv`, `plusGinv_mul_plusG`, `plusGauge`,
  `plusDoubledConjInt`, `plusGaugeInt_mul_kwPlusInt_mul`, `plusConjInt`, `plusConj_eq`,
  `plusConjMatrix`, `plusLeft0`, `plusRight0`, `plusLeft1`, `plusRight1`,
  `plusRight0_isIntertwiner`, `plusLeft0_isIntertwiner`, `plusRight1_isIntertwiner`,
  `plusLeft1_isIntertwiner`, `kwGHZOrd`, `kwGHZTau`, `kwGHZGauge`, `conjMatrix_kwGHZGauge`,
  `kwGHZ_remainder_apply`.
- `PVBS/PVBSComplexPhaseGap`: `parentInteraction_pvbs_complex_two_apply`,
  `toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply`,
  `toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_complex_decomposition`,
  `isGapped_hamiltonian_parentRingInteraction_pvbs_complex`,
  `hamiltonian_parentRingInteraction_pvbs_complex_gap_exact_of_phase_pow_eq_one`,
  `hamiltonian_parentRingInteraction_pvbs_complex_eventual_gap_le`.
- `PVBS/PVBSCriticalGap`: `pvbs_fourierMagnon_ne_zero`,
  `toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_critical_fourierMagnon`,
  `pvbs_fourierMagnon_mem_orthogonal_kernel`.
- `PVBS/PVBSCriticalMagnon`: `toEuclideanLin_parentRingInteraction_term_pvbs_critical_oneMagnon`,
  `toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_critical_oneMagnon`,
  `toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_critical_uniformParticle`.
- `PVBS/PVBSHamiltonian`: `toEuclideanLin_parentRingInteraction_term_pvbs_two_apply`,
  `toEuclideanLin_parentRingInteraction_term_pvbs_decomposition`.
- `PVBS/PVBSOpenChainGap`: `toEuclideanLin_parentChainInteraction_term_pvbs_complex_apply`,
  `exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs`,
  `exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_of_one_lt_norm`,
  `not_exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_of_norm_eq_one`.
- `Rings/EisensteinCertificates`: `ofEisenstein`.
- `Rings/GoldenRing`: `MultiBlockCompression.ofGolden`.
- `Weyl/Charges`: `sortedWord`, `length_sortedWord`, `wordCharge_sortedWord`,
  `residues_eq_of_degree_charge`, `not_central_counts_seven`, `countCharge_eq_zero_iff`,
  `exists_counts_seven_of_charge`, `exists_word_seven_of_charge`, `exists_counts_eight_of_charge`,
  `exists_word_eight_of_charge`, `exists_three_five_decomposition`,
  `exists_central_counts_of_eight_le`.
- `Weyl/CyclicChargeDetection`: `exists_six_config_of_charge`,
  `exists_distinct_eight_cyclic_phases`, `exists_distinct_nine_cyclic_phases`,
  `mem_mpvSubmodule_of_cyclic_local_membership`.
- `Weyl/LetterRelations`: `rootCharacter_one`, `chargedWeyl_commute`, `threeLetterTensor_commute`,
  `threeLetterTensor_cyclic_commute`, `threeLetterTensor_pow_five`,
  `evalWord_five_letter_transfer`.
- `Weyl/LocalSpace`: `groundSpace_threeLetterTensor_same_charge`.
- `Weyl/SevenCyclicObstruction`: `exists_distinct_seven_cyclic_phases`,
  `eq_zero_of_seven_cyclic_agreement`, `eq_zero_of_seven_cyclic_local_membership`.
- `Weyl/ShortOverlapBridges`: `exists_six_overlap_charge_bridge`,
  `exists_seven_overlap_charge_bridge`, `eq_of_six_overlap_charge_edges`,
  `eq_of_seven_overlap_charge_edges`, `groundSpace_intersection_threeLetterTensor_eight`,
  `groundSpace_intersection_threeLetterTensor_nine`.
- `Weyl/WeylSpans`: `groundSpace_intersection_threeLetterTensor_of_eight_le`.
- `Z3/Z3AnomalousFusion`: `pairOrd`, `pairCoordNat`, `pairCoordNat_lt`, `pairCoord`,
  `uuGauge_mul_inv`, `uuGaugeInv_mul`, `uuConjEis`, `uu_conj_eq`, `uuRemainderEis`,
  `uu_remainder_eq`, `uuRemainderSupport`, `ddGauge_mul_inv`, `ddGaugeInv_mul`, `ddConjEis`,
  `dd_conj_eq`, `ddRemainderEis`, `dd_remainder_eq`, `ddRemainderSupport`.
- `Z3/Z3AnomalousInverseFusion`: `scalarOrd`, `scalarCoordNat`, `scalarCoordNat_lt`,
  `scalarCoord`, `udGauge_mul_inv`, `udGaugeInv_mul`, `udConjEis`, `ud_conj_eq`,
  `duGauge_mul_inv`, `duGaugeInv_mul`, `duConjEis`, `du_conj_eq`.
