# Long proofs in the MPS core

Proofs of 60 to 180 lines in `MPS/Tensor/`, `MPS/Transfer/`, `MPS/RFP/`, `MPS/CanonicalForm/`,
`MPS/ParentHamiltonian/`, `MPS/Operator/` and `MPS/FundamentalTheorem/Refinement/` were read
for general results that already contain the argument, and for arguments written out in several files.

## Arguments that occurred in several places

- **Convergence of powers to a projection.** If `a p = p a = p` and `p` is idempotent, then
  `(a - p) ^ n = a ^ n - p` for `n ≠ 0`, and a bound on the spectral radius of `a - p` gives a
  geometric bound. `Algebra/PowerConvergence.lean` states this once. The transfer-map decay in
  `Spectrum/QuantitativeGap.lean`, the fixed-point approximation, the correlation functions, the
  Gram operator and the uncle transfer map use it.
- **Peripheral spectrum of an irreducible left-canonical tensor.**
  `exists_peripheralEigenvalues_mapLM_eq_setOf_pow_eq_one` gives the period `m` with peripheral
  spectrum `{μ | μ ^ m = 1}`. The blocking theorem passed to the adjoint map in a weighted inner
  product and took a common power of the peripheral eigenvalues. `SectorNormalization.lean` and
  `LeftCanonical.lean` had rebuilt the period in the same way.
- **Adjoint maps.** The spectrum of the adjoint family and the adjoint of a blocked map come from
  `Kraus.peripheralEigenvalues_mapLM_conjTranspose` and the trace adjoint of
  `Kraus.transferMap_block`. The files on cyclic sectors constructed a Frobenius inner product each
  time.
- **Cyclic sector decompositions.** Four existence theorems in three files listed the properties of the
  projections and corner isomorphisms one by one, although `IsCyclicSectorDecompWith` states them. The
  predicate now stands in `CyclicSectorRelation.lean` and all of them refer to it. That the sectors are
  left-canonical, nonzero and reproduce the blocked vectors follows from the predicate by lemmas.
- **Nearly orthogonal ground spaces.** `not_groundSpace_le_of_forall_norm_inner_le` replaces the same
  argument in `PeriodicBlockSeparation.lean` and `GVBSMinimalGenerators.lean`.
- **Equal open-boundary spaces.** About thirty statements and steps of proofs in `MPS/ParentHamiltonian/`
  compared two ground spaces after mapping both to the Euclidean space of configurations. They now
  compare the ground spaces themselves, which is equivalent because the map is injective. Two theorems
  then coincide with existing ones and are removed. `groundSpace_block_congr` states that equality of
  ground spaces passes to blocked tensors.
- **Copy independence of sector weights.** In `SimpleTensor.lean` the idempotent and the
  scale-invariant statement had the same proof, which is now one lemma on a scalar multiple of a matrix.
- **Rings of positive length.** About sixty statements on rings of `N` sites in `MPS/ParentHamiltonian/`
  constructed the instance `NeZero N` inside the statement from `L ≤ N` and `0 < L`, and again in the
  proof. They now take `[NeZero N]`. Only the definitions `MPSTensor.IsCommutingParentHam` and
  `MPSTensor.IsNNCPH`, which are used at every length including zero, keep the old form.
- **Decomposition under projector closure.** An irreducible corner is an isometry whose range
  projection commutes with the tensor and whose corner tensor is irreducible. Corners of corners are
  corners, so the induction only adds range projections. The orthogonality of the ranges and the
  intertwining relations follow at the end, instead of being carried as seven conjuncts.
- **Limit of finite-ring correlators.** `tendsto_mpvConnectedCorrelator_limitCorrelator` follows from
  the bound \(Cr^h\) of `exists_norm_mpvConnectedCorrelator_sub_limitCorrelator_le`; it had repeated
  the expansion in powers of the complementary transfer map.
- **Perron eigenvectors and gauges.** The unital, left-canonical and diagonal gauges are the general
  spectral gauge of QICLean, applied to the tensor or to its adjoint family.
- **Cyclic path sum.** `trace_evalWord_eq_sum_cyclic` is `Matrix.trace_ofFn_prod_eq_sum_cyclic`.
- **Reordering sums.** The three-site collapse, the closure at the middle site and the four-fold sum
  in the boundary presentation built an equivalence of index types for each reordering. Sums over
  pairs with `Finset.sum_comm` or one lemma on the reversed sum suffice.
- **Phase classes.** Multiplicities and weights of the classes of equal states are sums over the
  fibres of the map to the class, so `Finset.sum_fiberwise` gives the two sum identities.
- **Form II gauge.** `NormalBlocks/FormII.lean` repeated the calculation of
  `GaugeEquiv.of_coisometry_reconstruction`.
- **Spaces of maps of rank at most one.** They have a common range line or a common kernel hyperplane
  (`Matrix.rank_le_one_dichotomy_linearMap`). An irreducible space of `2 × 2` matrices therefore
  contains an invertible matrix; the former proof repeated the dichotomy in coordinates. The bound
  `dim (S M + M S) ≥ 3` applies one lemma to left and to right multiplication.
- **Duality in the root-rank bounds.** `five_le_finrank_pow_of_irreducible` embeds the space of
  rank-one left factors into the dual of `S ^ (q + 1)` and counts dimensions there. A plane of last
  rows in `rank_le_three_four_by_ge_five_classification` is the kernel of a functional.
- **Inverse edges of the fusion pentagon.** Nine proofs in `Operator/Fusion/CompleteZipperFusion*.lean`
  multiplied two reindexed block-diagonal matrices with inverse blocks. They now use
  `Matrix.submatrix_blockDiagonal'_mul_eq_one`. The pentagon cancels the synthesis map by its analysis
  map as matrices, and its inverse form is the uniqueness of the inverse.
- **Two-site operators in a window of three sites.** `placeAlong_placeAlong` places the two-site
  terms of a longer ring into the window `(i, i + 1, i + 2)`. `LocalSupportTransport.lean` had
  compared configurations site by site for each of the two terms. The commutator on a longer ring is
  then the placement of the commutator on three sites.
- **Lifts of a pair operator to three sites.** In `KroneckerTransport.lean` the physical matrix, its
  adjoint and the pair lifts are Kronecker products, so their products follow from
  `Matrix.mul_kronecker_mul`. The statements for the right pair follow from those for the left pair by
  taking adjoints.
- **Conjugation by a unitary matrix.** Three files on physical sectors proved again that conjugation
  by an isometry preserves products and commutes with reindexing and Kronecker products. They now use
  `Matrix.singleKrausMap_mul_of_isometry`, `Matrix.reindex_singleKrausMap` and
  `Matrix.singleKrausMap_kronecker` of QICLean, and `Matrix.reindex_mul` for products.
- **Closures in new physical coordinates.** The two-, four- and `N`-site closures compared nested
  sums through an intermediate form of each side. One bijection of the index set suffices.
- **Direct sums of scalar tensors.** All matrices in `GaugeBlockingCounterexample.lean` are diagonal,
  so the gauge identity is an identity of diagonal entries and no enumeration is needed.
- **Products of reindexed matrices.** Direct sums, tensor products, boundary closures and window
  operators restated each reindexed product through a linear equivalence before multiplying. The
  square case is `Matrix.reindex_mul`, the rectangular one `Matrix.submatrix_mul_equiv`. Sums over
  pairs of Kronecker products are `Matrix.sum_kronecker_sum`.

## Changed statements

`exists_block_isPrimitive_of_TP_of_isIrreducibleFamily` assumed the positivity of the bond dimension
twice, as `[NeZero D]` and as `0 < D`. The second hypothesis is removed.

The existence theorems for cyclic sector decompositions conclude `IsCyclicSectorDecomp` or
`IsCyclicSectorDecompWith`. Their hypotheses are the same, except that the versions for periodic tensors
take `[NeZero m]`, which periodicity implies.
`primitive_and_irreducible_sectorBlocks_of_cyclic_decomp_after_blocking` and
`sectorBlocks_not_gaugePhaseEquiv_of_ne` (since replaced, see
`2026-12-25_irreducible_forms_assertions.md`) take the predicate as a hypothesis. The first thereby assumes
the commutation and trace relations, which it did not need. Neither assumes any longer that the
sectors are nonzero, and the second no longer assumes that they are left-canonical.

The statements on equal open-boundary spaces are written with `groundSpace A N = groundSpace B N`, or
`≤`, or a supremum of ground spaces. These names lose the prefix `map_`:
`groundSpace_le_of_isometric_cointertwiner`,
`groundSpace_blockTensor_toTensorFromBlocks_eq_iSup`,
`toMatrix'_parentInteraction_eq_of_groundSpace_eq` and
`hamiltonian_parentChainInteraction_eq_of_groundSpace_eq`.

Theorems whose rings have a quantified length also take the instance: `∀ (N : ℕ) [NeZero N], R ≤ N →`
instead of `∀ (N : ℕ) (hN : R ≤ N), haveI : NeZero N := …`. The theorems of
`KernelChainGroundSpace.lean` and `toLp_mem_zeroSpace_parentRingInteraction_of_mem_chainGroundSpace` no
longer assume `0 < N` next to it. In
`isometricDeformation_hamiltonian_translationInvariant_commute_of_isOnSiteSymmetricUpToPhase` the
hypothesis `2 ≤ N` was not used and becomes `[NeZero N]`.

`MPSTensor.SectorDecomposition.gaugedTensor` names the tensor
\(i\mapsto X\bigl(\bigoplus_{j,q}\mu_{j,q}A_j^i\bigr)X^{-1}\), whose formula with its change of bond
index was written out in every statement of `SimpleTensor.lean`. The spectral radius of a transfer map
is written `spectralRadius ℂ (Module.End.toContinuousLinearMap _ (Kraus.mapLM A))`; the matrix space
is determined by the map.

## Removed declarations

The existence theorem, `cyclicNextOfPos` and the two theorems beginning with `map_groundSpace` are
superseded by their replacements. The others had no
reference in Lean, the blueprint, the documentation or the scripts.

| Removed | Replacement |
|---------|-------------|
| `MPSTensor.reindex_three_mul` | `Matrix.reindex_mul` of QICLean |
| `MPOTensor.mul_firstSiteMatrix_apply` | none; `firstSiteMatrix_mul_apply` is the form in use |
| `MPOTensor.sum_mul_trace_eq_trace_sum_smul` | none; linearity of the trace |
| `MPSTensor.pos_of_wordTupleSpanTop_one` | none |
| `TNLean.MPS.AreaLaw.Hastings.trace_cutProductState_mul_of_isSupportedOn_left` | `trace_cutProductState_mul_mul` with the right operator equal to one |
| `TNLean.MPS.CanonicalForm.preservesCorner_of_adjoint_fixed_projection` | none; `MPSTensor.commutes_letters_of_adjoint_fixed_projection` gives the commutation it used |
| `MPSTensor.exists_cyclic_sector_decomp_with_letter_after_blocking_of_isPeriodic` | `exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic`, which contains it |
| `MPSTensor.cyclicNextOfPos` | `k + 1` in `Fin m` |
| `MPSTensor.conjTranspose_kraus_setup` | none; `Kraus.isIrreducibleMap_mapLM_conjTranspose` and `Kraus.isUnital_conjTranspose` |
| `MPSTensor.map_groundSpace_eq_iSup_of_isometric_sector_resolution` | `groundSpace_eq_iSup_of_isometric_sector_resolution` |
| `MPSTensor.map_groundSpace_block_le_toTensorFromBlocks` | `groundSpace_block_le_toTensorFromBlocks` |
| `MPSTensor.exists_blockDecomp_of_adjoint_fixed_projections_with_letter_and_isometry` | `commutes_letters_of_adjoint_fixed_projection` with `exists_blockDecomp_of_commuting_projections_with_letter_and_isometry` |
| `MPSTensor.exists_eventually_fixed_mps_of_prime_length_bound` | `exists_normal_eventual_ground_data_of_prime_length_bound`, which also gives normality and the kernel inclusion |
| `MPSTensor.quasiLocalCommutator_limit_gap_of_blocking` | `exists_tendsto_quasiLocalCommutator_ge`, the limit statement for any functional and any lower bound on the local energy, applied to `quasiLocalCommutator_gap_of_blocking` |

## Read and left as it is

- `isNBlkInjective_succ_of_cyclicSector_ne` and `exists_cyclic_wordSpan_eq_of_isPeriodic`: the length
  is the quantitative count of words.
- `exists_sector_form`, `hamiltonian_parentChainInteraction_gap_of_sparse_grouped_and_terminal` and
  `uncleTwoWallTransfer_factorization_bound`: constructions whose steps are specific to the result.
- `uncleBoundaryLetter_mixedMapSpectralRadius_lt_one` proves the equality case of the
  Kadison--Schwarz inequality for a mixed map through a block-diagonal family. QICLean has the direct
  statement as the private theorem `intertwining_of_mixed_eigenvector`, which would shorten this proof
  if it were public.
- `exists_isIsometryOn_mul` and `exists_coeff_eq_of_cutRank_le`: constructions whose steps are
  specific to the result.
- `exists_norm_mpvConnectedCorrelator_sub_limitCorrelator_le`: the length is the bookkeeping of
  constants that do not depend on the windows.
- `exists_normal_blocks_of_no_small_divisor`: assembles the canonical form, the periodic
  representatives and the phase classes, each through its own theorem.
- `BoundedRank/`: `exists_leftCanonical_generators_of_isPure`, `exists_matrix_corner_of_irreducible`,
  `eq_zero_of_forall_orbit_eq_zero_of_mem_extremePoints`, `exists_letters_of_matrix_corner` and
  `exists_letters_of_halfChain` are the successive steps of one theorem, without a common argument.
- `GVBSMinimalGenerators.lean`: `single_block_proj_eq_one_of_common_isometries` represents the
  observable algebra on one copy, and the characterization of pure states assembles named results.
- `finrank_le_of_line` in `Refinement/LineCompression.lean`: one dimension estimate that already covers
  all bond dimensions.
- `IsOpenMPS.extend_interval_by_configuration` and a common form of the gauge data in
  `StringOrderAux.lean` can be shortened further. Another open pull request edits these files.
- `Operator/OperatorGroup`: `isMulCocycle₃_omega` compares five fusion trees, and each identification
  is needed; `d₂₃_lSymbol` does the same for permuted blocks. `leftHalfOperator_triple_crossing_eq` and
  `mpo_mulVec_twoWallMPV` close traces around two walls.
- `Periodic/Blocking/FixedSpace`: semisimplicity on the fixed space and the average over an orbit.
- `exists_rectangular_maps_to_cutBasis`, `BNTThreeSiteReducedClosure.lean` and
  `MinimalAuxiliaryAlgebra.lean`: a lift with normalised end points, the splitting of words of length
  `L + 3`, and the homomorphism that lifts a corner.
- `skew_intertwine_pair_eq_smul_one` and the normal form of `RowBorderedSkewRect.lean`: calculations
  with explicit `3 × 3` and `4 × n` matrices.
- `DimFiveCompElim.lean`: dimension counts that already share one bilinear lemma.
- `exists_unitary_stepOrbit_decomposition_toTensorFromBlocks`: collects the orbit decompositions of all
  blocks; the resolution of the identity and the unitary come from general lemmas.
- `exists_line_of_finite` in `RectRankTwoCompression.lean`: one argument for every rank `r`.
- `exists_periodic_faithful_stationary_of_periodic_groundSpace_support`: selects representatives,
  resolves cyclic sectors, averages over translations and drops the blocks of weight zero, each through
  its own theorem.
- The pairs of theorems with nearly equal statements in `PeriodicSectorDecomposition.lean`,
  `CyclicSectorRelation.lean`, `PeriodicBlockFamilyPresentation.lean`,
  `QuasiLocalEventualKernelGap.lean`, `EntanglementSpectrum.lean`, `DomainWallStringExchange.lean`,
  `QuadraticReconstructionConverse.lean`, `BoundaryZipperUniqueness.lean` and
  `UniquenessAllReductions.lean`: the later theorem already follows from the earlier one.
- `ProjectorDefect/OverlappingWindows.lean`, `VaryingBond/Staircase.lean` and
  `NilpotentDeletionObstruction.lean`: induction or estimates in which each step occurs once.
- `periodic_pairwise_trace_vanish` and `printedFMatrix_mixed_pentagon`: assemble named results.
- `CommutingBondEtaCyclicCore.lean`, `BlockIsometryState.lean`, `FrameOperator.lean` and
  `MutualInfoMonotone.lean`: the reindexings are of different index sets.
- `Operator/Product/BlockOp.lean`: the four channel identities differ in the order of the factors, and
  a common statement would be longer than the proofs.
- `PhysicalSectorProjectorTransport.lean`, `RecurrentSectorRephasing.lean` and
  `PhysicalSectorSupportRecurrence.lean`: the splitting of a vector over two alphabets, the phases
  along a closed walk, and the return path are each proved once.
