# Matrix product state preparation: long proofs

The proofs of at least 80 lines in `TNLean/MPS/Preparation/` were read, except those in
`Inhomogeneous/`.

## Shortened

| Result | Now |
|---|---|
| the three `eventually_one_half_lt_infidelity_of_*` theorems (`Normal/DepthLowerBound.lean`) | consequences of the logarithmic lower bound `exists_log_le_of_infidelity_le_one_half` and its version for normal tensors, which move to this module |
| `exists_blockApproximationError_le_mul` (`Normal/BlockApproximationError.lean`) | one bound on the normalized overlap for two or more blocks |
| the estimates for the overlapping-block counterexample (`BlockSum/OverlappingBlockCounterexample.lean`) | one set of bounds for the two amplitudes |
| `exists_pos_algebraMap_le_blockSumGramLimit_add` and the lower bound in `BlockSum/RelativePositivePart.lean` | both use `Matrix.PosDef.exists_pos_forall_sub_smul_one_posSemidef`, a common lower bound for finitely many positive definite matrices; the first no longer assumes trace one |
| `exists_unequalMERA_every_length` (`Normal/TreeMERARegisters.lean`) | uses the choice of the block length in `exists_preparation_of_block_error_every_length` |
| `exists_log_depth_sectorEncoder_conversion_of_block_approximation` (`SectorEncoder/SectorEncoder.lean`) | uses the same choice, in the form `exists_depth_le_of_block_error` |
| `exists_isUnitaryCircuit_le_log_of_mpvState_ne_zero` (`Normal/LogDepthPreparation.lean`) | one depth estimate for the two circuits |
| the polar trees in `Tree/PolarMerge.lean` and `Tree/SupportedPolarTree.lean` | instances of `IsometryTree.exists_matrix_eq` |
| `exists_isMeasurementConversion_blockIsometryState` | the case of one label and full support of `exists_isMeasurementConversion_sum_blockIsometryState`; it moves to `Measurement/CoherentBlockTreePreparation.lean` |
| `exists_relative_diagonal_deficit_le` (`BlockSum/RelativePolarCompression.lean`) | nonnegative complex numbers handled by the Mathlib lemmas |
| the unblocking of one layer (`Circuit/RingUnblock.lean`) | the gates and the on-site operations of a layer act on pairwise disjoint arcs that cover the ring, so their product is one parallel circuit whose matrix elements are those of the layer; no product of two matrices is expanded. The depth constant of `exists_unblockRing_depth_factor` becomes `K₂ + 2K₁`, and the statement asserts only that a constant exists |
| `exists_isQCccBlock_reset_basis` (`Measurement/MPSQCccClassification.lean`) | QICLean's one round of measurement and correction, `exists_isQCccBlock_measure_correct`, on all sites; after each outcome the vector lies on `x₀`, the coefficient comes from trace preservation, and the channel is fixed by its values on positive semidefinite matrices. Five private lemmas go |
| `exists_blockIsometryState_eq_smul` (`Measurement/SupportedBlockApproximation.lean`) | the state is normalized before the pair vector is built, so the norm of that vector is not computed again |

## Removed declarations

| Removed | Now |
|---|---|
| `MPSPreparation.tree_height_bound` | `exists_tree_cost_le`, through the common choice of the block length |
| `MPSPreparation.blockIsometryState_eq_mulVec` | `chainBlockIsometryState_eq_mulVec`, of which it was the constant case |

## Read and left

- `SectorEncoder/SectorEncoderRates.lean`: the two families in the rate estimates share their
  parameters, and a statement for one family would repeat them.
- `Normal/DepthLogBound.lean` and the prescribed-accuracy theorem at every length: different statements,
  with depth `min(N, q)` and with a prescribed state.
- `Circuit/UnequalRegisterTreeState.lean`: hypothesis lists are repeated, proofs are not.
- `BlockSum/BlockSumUnitary.lean`, `Polar/SequentialFactorization.lean`,
  `Sequential/SequentialTransition.lean`, `Sequential/StaircasePreparation.lean`: explicit isometries and their
  extension to unitaries.
- `BlockSum/GHZSectorParent.lean`, `Correlations/`: explicit counterexamples and direct estimates.
- `Normal/DepthLowerBound.lean` and `Normal/DepthLowerBoundCore.lean` (averaging bound), and
  `Circuit/WindowGHZ.lean`: no step occurs twice.
- `Measurement/SupportedBlockApproximation.lean`: the chain of one block needs its support condition, and
  has no counterpart elsewhere.

## Block sums: the shared final estimate

The final estimates for repeated blocks
(`exists_approximationError_le_repeatedOverlappingBlockSum_sq_of_two_le`,
`BlockSum/RepeatedSecondOrderBlockError.lean`) and for overlapping blocks
(`exists_one_sub_norm_inner_sum_blockIsometryState_le`, `BlockSum/OverlappingBlockStates.lean`)
end with the same three steps. These now live in the new module
`BlockSum/BlockErrorEstimates.lean`, and both proofs use them:

- `norm_lt_one_of_exp_neg_div_correlationLength_lt_one`: a rate `e^{-γ/ξ} < 1` forces `|λ₂| < 1`.
  It was private in the repeated-block module.
- `sum_add_le_mul_exp`: bounds `a_p ≤ C_p u e^{C_p u}` and `η ≤ K u` add up to one bound of the same
  form. Both final `calc` blocks were this.
- `exists_abs_norm_div_sqrt_sq_sub_one_le`: the relative norm of a combination of block states is
  exponentially close to one. It replaces the private `exists_abs_norm_mpvState_div_sq_sub_one_le`
  and a 13-line block of the overlapping-block proof.

The last result belongs beside `exists_abs_sum_norm_sq_sum_mpv_sub_le` in
`BlockSum/OverlappingBlockOverlap.lean`. It moves there, and the new module goes, once the open
revision of that file has merged.

In the same pass:
- `exists_norm_trace_prod_blockPosTensor_sub_le` now uses QICLean's `Matrix.l2_opNorm_mul_le_one`
  in place of a seven-line `calc`.
- In `BlockSum/RelativePolarCompression.lean`, two restatements go, and one bound on a row is
  stated once instead of twice.

The two scalar steps occur nowhere else in `Normal/`, `Polar/` or `Correlations/`: those use
only the converse bound `exp_neg_div_correlationLength_le_one`. So the module stays in `BlockSum/`.

To do, after the open revision of `OverlappingBlockGram`, `OverlappingBlockOverlap` and
`SectorEncoderRates` has merged:
- Move `exists_abs_norm_div_sqrt_sq_sub_one_le` into `OverlappingBlockOverlap` and remove
  `BlockErrorEstimates`.
- The Gram estimate (`exists_norm_gram_sum_sub_le`) and `exists_abs_sum_norm_sq_sum_mpv_sub_le`
  split the diagonal from the off-diagonal terms in the same way. Sum over pairs instead, as in
  `norm_sum_star_mul_sum_div_sub_one_le`.
- The weighted entry sum at the end of the encoder rate in `SectorEncoderRates` has the form of
  `sum_add_le_mul_exp` without the last term; check whether that lemma serves it.

Left alone:
- `norm_mpvState_sq_sub_norm_sum_mpvOverlap_sq_div_le`, `norm_polarPos_sub_mul_sum_le`,
  `exists_norm_diagonal_relative_overlap_sub_one_le_sq` and `exists_blockSumUnitary` share no
  estimate with the proofs above. They use, in order: a projection at one site, a Sylvester
  equation, a trace-power bound for idempotents, and an explicit isometry.

`Inhomogeneous/InhomogeneousLongRangeTree.lean` constructs the same legs on registers as
`exists_injective_cfg_last_eq_zero`; it can use that lemma when the module is next changed.

## Normal, Polar and Correlations

Every proof of at least 30 lines in `Normal/`, `Polar/` and `Correlations/` was read.

Shorter arguments:
- `exists_approximationError_le_polynomial_of_uniformBlocks` (`Normal/AllLengthPolynomialAccuracy.lean`)
  is the case `γ = 1/2` of `exists_approximationError_le_polynomial_of_rate`.
- `exists_isPreparedInDepth_allLengthPolynomialState` loses two facts it never used.
- In `mixedPolarFullInputCounterexample_spec` and the basis products of
  `Polar/MixedSequentialSupport.lean`, identical cases are handled once.
- `exists_norm_sub_inner_smul_sq_le_mpv` (`Correlations/BlockVariance.lean`) no longer restates the
  covariance; unification already gives it.
- A nonzero eigenvalue of `E - |σ⟩⟨1|`, for a trace-preserving `E`, is an eigenvalue of `E`. This is
  now one lemma, `trace_eq_zero_and_eq_smul_of_sub_fixedPointProj_eq_smul`, in
  `CanonicalForm/FixedPointApproximation/PositivePartRate.lean`. It serves:
  - the second bound of `norm_le_of_hasEigenvalue_transferMap_sub_fixedPointProj`, which now splits
    on `z = 0` instead of on `tr X = 0`;
  - `transfer_eigenvalue_of_complement_ne_zero` (`Correlations/PhysicalObservableGauge.lean`).

  QICLean's `compl_eigenvalue_norm_lt_one_of_primitive` (`Channel/Peripheral/Spectrum/Spectrum.lean`)
  proves the same step and can use the lemma once it moves to QICLean at the next version update.

Shorter writing:
- Mathlib lemmas in place of computations:
  - `Complex.re_eq_norm` and `Complex.eq_re_of_ofReal_le` in
    `exists_norm_trace_prod_transferMatrix_sub_one_le_sq`;
  - `Matrix.injective_pair_iff_ne` in `exists_hermitian_vector_functional_compl_pow`;
  - `mul_left_eq_self₀` in `trace_eq_zero_of_transferMap_eq_smul`.
- `calc` chains closed by `linarith`, `nlinarith`, `linear_combination` or a `rw` chain:
  - `exists_mul_log_le_of_infidelity_le_one_half_of_isNormal`;
  - `exists_mpvState_ne_zero_of_le`;
  - the gate count of `exists_blockUnitary_of_equiv_mul`;
  - `exists_decayingCorrelations`;
  - the isometry in `Polar/MixedSequentialFactorization.lean`.
- Shorter `simp` calls in `Correlations/SimpleDominantCorrelationExpansion.lean`.
- Elaboration times do not change: `Polar/BlockGateUnitary.lean` goes from 3.0 s to 2.7 s and
  `SimpleDominantCorrelationExpansion` from 4.3 s to 4.5 s.

Kept:
- The `calc` of `exists_depth_isTheta_log`: it shows the chain
  `T ≤ c₀ log(N/ε) ≤ |c₀| log(N/ε) ≤ |c₀| (1 + log ε⁻¹ / log 2) log N`.

Left alone:
- `jordanCounterexampleTensor_spectrum`, the uniqueness of the fixed pair, the generalized
  eigenspaces, and the binomial and Jordan expansions: already compact. One three-line step repeats,
  too short for a lemma.
- `Polar/CompatibleSeedCircuitEquivalence.lean`: its `change` unfolds a local definition.
- `polynomialBlockLength_bounds`: `linarith` needs its `change`.
- `IsometricPolarMerge` and `BondEmbedding`: already short.
- The private `isIsometry_of_mul_isIsometry` (`AreaLaw/LocalSolution/DegeneratePhysicalHierarchyTTN.lean`)
  would save three lines in `MixedSequentialFactorization` if made public. Not worth a change to
  another module.
