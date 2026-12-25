# Matrix product operators and cut ranks in the low-energy algorithm

This note records a reading of `MPO/`, `RegionalFactors/`, `SoftTruncation/`, `FrustrationFree/`
and `PhysicalDGSampleOnceOutput.lean` in `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/`, for conclusions
stated twice, arguments that repeat a library result, and long proofs. `QueryProgram/`,
`LowDensity/`, `DegenerateGround/`, `Truncation/` and `ImprovingFamily/` are not covered.

## Conclusions stated once

The regional truncation of a frustration-free chain is a regional replacement of the even and odd
bonds inside its interval. Its cut rank was nevertheless bounded by a second development of parity
products and exterior sums. The bound `q² + 3` now follows from the one for replacements, whose own
cases (cut inside the region, cut outside it, region at an end of the chain) share one splitting of
the exterior terms.

| Removed | Use instead |
|---------|-------------|
| `operatorSchmidtRank_physicalParityProduct_le_sq`, `operatorSchmidtRank_physicalParityProduct_le_one`, `sum_operatorSchmidtRank_physicalParityProduct_le` | `rank_regionalProjectionMatrix_le_sq`, `rank_regionalProjectionMatrix_le_one`, `rank_evenBonds_add_rank_oddBonds_le` |
| `exists_physical_dg_sampleOnce_ritz_polynomial_bound_with_constants`, `exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy_high_prob` | `exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy`; the second is the failure probability `1 / L ^ 2` |
| `exists_softTruncation_mpo_of_accuracy` | `exists_softTruncation_mpo_of_accuracy_of_base` with `softHeat_base_bounds` |
| `exists_regional_softTruncations_hermitian_mpo_of_accuracy`, `exists_regional_softTruncations_mpo_buffered_spectral_comparison` | `exists_selected_regional_softTruncations_hermitian_mpo_of_accuracy`; its spectral comparison is QICLean's `Matrix.IsHermitian.isCloseTo_spectralSpanLE_pair_of_norm_sub_le` |
| `exists_interval_physical_soft_closeness_and_mpo` | `exists_interval_physical_scaled_soft_low_energy_closeness` and `exists_softTruncatedHamiltonian_mpo_of_accuracy`, which it joined |
| `exists_five_region_soft_middle_mpo_approximation`, `exists_native_soft_middle_mpo_approximation` | `exists_uniform_native_soft_middle_mpo`, whose tensors do not depend on the energy centres |
| `exists_physical_soft_middle_cluster` | `Real.exists_soft_cluster_parameters` for the parameters, `exists_five_region_soft_uniform_clusters` for the spectral cluster and the closeness of every Hermitian approximation, and `exists_uniform_native_soft_middle_mpo` for the operator |
| `changingRegionalMiddleFamily_trace_and_global_decomposition`, `exists_retainedStackCore_traceChainOperator` | `changingRegionalMiddleFamily_mpo_and_global_decomposition`; the trace presentation is the general one for operators with small cut ranks |

## Shorter proofs

* Entries of the commuting product of segment operators: QICLean's formula for operators placed on
  disjoint windows, in place of an induction over the family.
* Cut ranks of placed operators: products of operators supported on both sides of the cut.
* Boundary trace of the explicit cluster operator: the trace against a matrix unit.
* Growth comparison in the middle-bond counterexample: asymptotics, in place of explicit estimates.
* Collar blocks: matrix multiplication, since the block is a product with two diagonal projectors.

## Read and left

| Item | Reason |
|------|--------|
| `SoftFamilyResiduals`, the reverse residual of a single region | the single-region constants are sharper |
| `exists_five_region_soft_uniform_clusters`, `norm_five_region_soft_three_bulk_le` | quantifiers or constants not covered by the general theorem |
| `exists_uniform_native_soft_middle_mpo`, `exists_native_heat_atom_mpo` | the length is the choice of tensors before the centres |
| `exists_physical_dg_sampleOnce_printed_step_closeness` | a different schedule, that of the source |
| `exists_intervalSlice_changingRegionalMiddleFactor`, `exists_common_physical_aeval_mpo_family_fin_bond_one` | no repeated part found |
| `clusterPrefixSegmentSum_succ` | one bijection between families of segments, each step used once |
| `transfer_eq` and the pairing with the core Hamiltonian | the recursion is the content of the lower bound |
| `exists_physical_selected_window_fixed_middle_data`, `exists_physical_twoMarkerCoefficient_prescribed_middle_decomposition` | the length is in the statement |
| `threeRegion_apply_eq_zero_iff` | the family contains window terms besides the three regional replacements |

## Complete conclusions without a use

`exists_finite_natural_retained_core_family` and `prod_actual_natural_affine_eq` are not used by
another theorem and no other statement implies them. They are kept.
