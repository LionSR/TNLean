# Long proofs in the one-dimensional area law

This note records a reading of the long proofs in `TNLean/MPS/AreaLaw/` outside
`LowEnergyAlgorithm/` and `GroundStateAlgorithm/`: first those of 80 lines or more in
`ChebyshevAGSP/`, `SweepPreparation/`, `ProjectorFactorization/` and `Entropy/`, then those of 70
lines or more in these and the remaining directories. No existing statement was changed.

## Shortened

- `Entropy/AreaLaw.lean`. Information at logarithmic separation was proved twice, for the chain and for
  a finite integer domain. The choice of the two buffers and the comparison of distances is now one
  private lemma on an arbitrary graph, `mutualInformation_le_of_information_reset`. The chain is the
  path graph and the domain is its line graph. The constant of the chain changes from
  `3 C (2 + b) + 3` to `3 C (2 + b) + 4`; it is existentially quantified in the theorem.
- `ChebyshevAGSP/OptimizedInitialScale.lean`. The two choices of the initial width, with and without the
  logarithm of the inverse gap, share the bounds on the width and on its logarithmic rank cost. These
  are now the private lemma `aklv_initial_width_core`.
- `SweepPreparation/BandDissolution.lean`. The owners after the first and the second death are
  `main₅_owner_eq` and `main₆_owner_eq`, both from the normal form of the owner after the exchange. The
  first was derived twice, once by a longer case distinction in `ProtocolSweepLocalCircuits.lean`.
- `ProjectorFactorization/RelativeEntropyGain.lean`. Two steps cite QICLean: the support of an adjoint,
  and the projection onto a unit vector.
- `ChebyshevAGSP/ChebyshevProjector.lean`. One positivity statement serves the three cut blocks.
- `Chain/ThreeRegionSupport.lean`. The left and the right window were treated by two mirrored lemmas
  and the three bulk operators by three further steps. All are operators on an interval that meets
  neither cut. One private lemma, `exists_regionalSum_of_interval`, now treats such an operator, and
  the regional form of the two-window family applies it to every label. The last theorem of the file
  sums over all labels of a window, since the omitted terms vanish.
- `Chain/TwoCutEdgeSupports.lean`, `ChebyshevAGSP/SchmidtRank/WindowFrequencyRank.lean`. The positions
  of an edge relative to a cut are one case distinction followed by linear arithmetic.
- `Spectral/TwoWindowPolynomialCutRank.lean`. The spectators of the single-window estimate are placed by
  the standard embedding `Fin.natAddEmb`, and one statement on intervals replaces the comparisons
  of the moved supports.
- `LocalSolution/PhysicalPeriodicPairs.lean`, `LocalSolution/DegeneratePhysicalHierarchyTTN.lean`. The
  support, norm, centring and total error of the periodic pair operators do not use the ground
  space, but were proved once for a unique ground vector and once for a ground space of any finite
  dimension. They are now `periodicFilteredPair_locality`, used by both theorems, and the second
  no longer reproves the estimate of a single local filter.
- `LocalSolution/PeriodicPhysicalHierarchy.lean`. The projection onto a unit vector and its trace cite
  QICLean.
- `ProjectorFactorization/RelativeEntropyGain.lean`. The factorization hypothesis is passed on
  directly rather than restated.
- `Approximation/MPSApproximation.lean`. The square root of the tail bound is the root of a square.

## Read and left alone

The length of the following comes from independent estimates, each used once. Cutting them into
private lemmas would only move lines.

- `ChebyshevAGSP/`: `exists_aklv_cut_scaled_low_cluster`, `exists_cut_product_filtered_output`,
  `aklvFrustrationFreeRankBound_log_le`, `exists_aklv_frustrationFree_scalar_parameters`. The last two
  bound explicit constants by explicit constants, so an estimate up to an unspecified constant does
  not replace them.
- `SweepPreparation/`: `exists_protocol_isOpenMPS_norm_sub_phase_le`,
  `circuits_of_primitive_information`, `local_stage_circuits_of_primitive_information`,
  `exists_preparation_of_local_circuits`.
- `ProjectorFactorization/`: `cutoffPair_bounds`, `exists_supported_interactionAverage_approx`,
  `one_sub_kyFanNorm_le_of_factorization`, `relent_of_projectorFactorization`,
  `exists_isFactorizationAt_sqrt_decay`.

The following compare explicit constants with explicit constants, or treat separate ranges of one
parameter. An estimate up to an unspecified constant would prove a weaker statement.

- `ChebyshevAGSP/`: `aklv_certificate_log_rank_gt`, `exists_aklv_favorable_scalar_parameters`,
  `probabilityEntropy_le_aklvSequenceRankBound`, `robust_ground_of_clipped_ground_gap`.
- `ProjectorFactorization/`: `errorBudget_core`, `le_of_lindbladUhlmann`.
- `Entropy/`: `chainAreaLawConst_le_mul_log_cube`.
- `Approximation/`: `strip_bond_bound`.
- `ViableSet/`: `bondTrimSet_witness_with_reserve`.

Three further proofs were compared with their neighbours.

- `operatorSchmidtRank_two_window_pow_le_sum` in `Spectral/TwoWindowPolynomialRank.lean` is not a
  second copy of the single-window estimate. It splits a power by the frequencies of one bond in each
  window and bounds the rank across the middle region, where two cuts are crossed at once. The
  single-window estimate has one cut and follows by adding spectator sites.
- `frustrationFree_twoSidedEnergyTruncation_ground_gap` in
  `ChebyshevAGSP/FrustrationFree/FrustrationFreeFilter.lean` passes from a lower bound on the energy
  orthogonal to an eigenvector to a gap inequality on all vectors. The same step is the last part of
  `ContinuousLinearMap.exists_ground_gap_of_orthogonal_lower` in QICLean, where it is not a separate
  statement. It should be separated there and cited here.
- In `SweepPreparation/ProtocolPhysicalPreparation.lean` the statements of
  `exists_uniform_preparation_family` and
  `exists_physical_sampled_network_with_prefixCrossingLinks_le_1600` are most of their length.

Not yet read, all between 70 and 120 lines: in `ChebyshevAGSP/`, the remaining proofs of
`ClippedFilter.lean`, `ChangingTargetStep.lean`, `OptimizedTailParameters.lean`,
`PhysicalRobustness.lean` and the entropy bound of `SharpMPSApproximation.lean`; in
`ProjectorFactorization/`, `LemmaOneConstant.lean`; in `SweepPreparation/`, the stage circuits of
`ProtocolSweepLocalCircuits.lean`, `exists_uniform_sampled_block_column` and
`ProtocolSweepPlacement.lean`.

## Left for a later change

In `ChebyshevAGSP/FrustrationFree/FrustrationFreeMPSApproximation.lean` the filter of degree `s²` on a
window of width `s`, with its fixed vector, rank bound and contraction, is assembled three times, for
the initial and the enlarged window and for the entropy bound. One lemma would serve all three. The
file is being changed elsewhere.
