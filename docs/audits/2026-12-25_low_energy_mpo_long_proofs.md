# Long proofs in the matrix product operator and query parts of the area-law algorithms

An audit of the proofs of at least 70 lines in these parts of `TNLean/MPS/AreaLaw/`:
`LowEnergyAlgorithm/{MPO,SoftTruncation,QueryProgram}`, `LowDensity/AffineFilterTrimCore`, and
`GroundStateAlgorithm`. No public statement changes and no public declaration is removed.
The remaining directories of `LowEnergyAlgorithm` are covered by
`2026-12-25_low_energy_shortening.md`.

## Shortened

| Proof | Change |
|---|---|
| `operatorSchmidtRank_physicalSupportTruncatedExp_ge` (`MPO/PhysicalSupportClusterCounterexample`) | an entry of the truncated expansion is nonzero exactly when a retained word permutes the row to the column; this one equivalence replaces separate nonnegativity, lower-bound and vanishing lemmas. Every permutation comes from a word by Mathlib `Equiv.Perm.mclosure_swap_castSucc_succ`, instead of a construction by hand. The number of ones is counted once |
| `exists_common_physical_aeval_mpo_family_fin_bond_one` (`MPO/MiddleBondOne`) | a polynomial in `1 ⊗ A + C ⊗ B` is the value at `X = C ⊗ 1` of a polynomial in `A + B X`, instead of two inductions with index shifts; the two characterizations of bond dimension one are `isOpenMPS_one_iff_exists_eq_mul_prod` and `exists_operator_entries_eq_mul_prod`; the cut form of the exterior part is QICLean `IsSupportedOn.cutOperator_eq_one_kronecker` |
| `isOpenMPS_collarBlock_twoMarkerMiddleFactor` (`MPO/SelectedMiddleMPOFamily`) | one lemma for a cut in either collar; the right collar follows by exchanging a region with its complement |
| `exists_five_region_soft_structure`, `exists_five_region_soft_representation`, `norm_simultaneous_soft_original_residual` (`SoftTruncation/SoftFamilyResiduals`) | the splitting of the Hamiltonian into centred regional parts and crossing bonds is stated once |
| `bond_hamiltonian_eigenvalues_bounds` (`LowDensity/AffineFilterTrimCore`) | the upper bound is read off from `H ≤ (L - 1) 1` |
| `isIntervalOpenMPS_of_isIntervalSpanWithRankBound` (`QueryProgram/IntervalMPSBounds`) | the two relabellings of sites are `Equiv.subtypeEquiv` |
| `cost_genericMergeTreeProgram_le`, `cost_energyMergeTreeProgram_le` (`QueryProgram/{LDTreeProgram,EnergyTreeProgram}`) | both proved the same recursion over the halves of an interval; it is now `le_of_interval_halving` |
| `exists_dgAlgorithmProgram_success_poly_cost` (`QueryProgram/DGTreeCost`) | the ground space is nonzero by `spectralSpanLE_minEigenvalue_add_ne_bot` |

The degenerate and the low-density programs do not repeat the cost recursion: both are instances of
`cost_energyMergeTreeProgram_le`, and their final stages of `cost_treeFilterRitz_le`.

## Read and not shortened

The reasons for the proofs already discussed in `2026-12-25_low_energy_algorithm_operators.md` are
those given there, except for `exists_common_physical_aeval_mpo_family_fin_bond_one`, which is
shortened above.

- `clusterPrefixSegmentSum_succ`, `sum_finished_bulkPrefixExpected`, `bulkPrefixProd_apply_idle`:
  the case distinctions are those of the signalling tensor; each case occurs once.
- `exists_intervalSlice_changingRegionalMiddleFactor`, `coreRank_le_middleFamily_mul`: changes of
  coordinates between regions, each used once.
- `transfer_eq`, `coreBra_dotProduct_aeval`: the transfer recursion of the lower-bound example.
- `not_alvv_prop57_middle_bond_pow_for_bond_ge_two`: half of its length is the statement.
- `exists_common_physical_twoMarkerCoefficient_mpo_family`,
  `operatorSchmidtRank_cutOperator_twoMarkerMiddleFactor_le`, `actual_common_physical_mpo_card_le`,
  `actual_clipped_two_window_alphabet`, `exists_actual_clipped_polynomial_family_fin`: definitions
  of the data followed by one application of a lemma for each property.
- `exists_uniform_native_soft_middle_mpo`, `exists_native_heat_atom_mpo`,
  `exists_selected_regional_softTruncations_hermitian_mpo_of_accuracy`,
  `softClusterOrder_le_scaleFree`: explicit constants in the statement.
- `norm_five_region_soft_three_bulk_le`, `exists_five_region_soft_uniform_clusters`,
  `exists_single_region_soft_truncation_residuals`: sequences of different estimates.
- `valid_oracle_dg_tree_good`, `exists_dgAlgorithmProgram_valid_oracle_spec`,
  `exists_dgAlgorithmProgram_success_poly_cost` and their low-density counterparts,
  `ldAlgorithm_cost_le_quasipoly`, `dgAlgorithmCostBound_le_poly`: long statements; the proofs
  combine named lemmas.
- `energyTree_joint_failure_le`,
  `forallQueries_isBondBounded_energyMergeTreeProgram_of_valid`: one induction over the tree, with a
  different estimate for each query.
- `isIntervalOpenMPS_adjacentIntervalMerge`: a spanning family and its site relabelling.
- `leading_bounds_of_approximate_boundary_solution`, `re_inner_normalized_chainTrim_le`,
  `positiveChainGaussianApproximant_spec`, `exists_rational_size_bond_trimmed_family`,
  `isViable_sizeTrimmingSelectionWith`, `exists_uniform_positive_chain_successive_accuracy`,
  `one_sub_le_measureReal_sampledProjector`,
  `exists_sampledProjectorLetterBound_logarithmic_explicit_slope`: short steps with explicit
  constants, no repeated block.

## Not covered

- The frustration-free files of `QueryProgram`, which are being changed separately.
- The files changed by the open pull request #11573, among them `BoundaryState/Gluing`,
  `ViableVector/LeadingVectorPrecision`, `ViableVector/RationalSearch` and
  `MPO/PhysicalIntervalTransport`.
