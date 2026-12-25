# Repeated statements in the one-dimensional area law

The area-law development stated the data and the conclusions of several constructions of
arXiv:1602.08828v2 once per use, with near-copies of the same proof. Each now has one statement.
This note lists the public declarations that were removed and what replaces them. In every case
the removed conclusion is an instance of, or a part of, the replacement; no hypothesis was added.

## Two-window supports, cut ranks and hard truncation (#11470)

| Removed | Replacement |
|---------|-------------|
| `exists_threeCut_two_window_factors` | `exists_threeCut_two_window_factors_with_collars`, whose conclusion contains it |
| `operatorSchmidtRank_aeval_two_window_middle_cut_le`, `operatorSchmidtRank_aeval_two_window_left_cut_le`, `operatorSchmidtRank_aeval_two_window_right_cut_le` | `operatorSchmidtRank_aeval_two_window_bulk_cut_le`, one bound for a cut inside any of the three bulk regions |
| `exists_three_bulk_hard_truncation_spectral_comparison` | `exists_three_bulk_hard_truncation_good_projector`, whose conclusion contains it |

## Common families of matrix product operators (#11473)

`TwoWindowCore` holds the two windows and the operator between them, and
`TwoWindowCore.IsPolynomialFamily` states that one family of middle operators serves every
polynomial of degree at most `k`. The derived forms are consequences of this property.

| Removed | Replacement |
|---------|-------------|
| `exists_common_physical_polynomial_mpo_family_fin` | `exists_common_physical_polynomial_mpo_family`, relabelled by `TwoWindowCore.IsPolynomialFamily.comp_equiv` |
| `exists_common_physical_aeval_mpo_middleFirst_family_fin` | `exists_common_physical_aeval_mpo_family_fin` with `IsMiddleCombination.exists_middleFirst` |
| `exists_common_physical_aeval_periodic_family_fin` | `exists_common_physical_aeval_mpo_family_fin` with `TwoWindowCore.IsPolynomialFamily.exists_traceChainOperator` |
| `exists_common_physical_aeval_periodic_family_fin_bond_one` | `exists_common_physical_aeval_mpo_family_fin_bond_one` with `TwoWindowCore.IsPolynomialFamily.exists_traceChainOperator` |
| `exists_common_physical_chebyshev_viable_family_fin` | `exists_common_physical_aeval_mpo_family_fin` with `TwoWindowCore.IsPolynomialFamily.chebyshev_viable` |

## Soft truncation of one interval

`SoftWindowComparison` states the comparison of the two low-energy windows, and
`HasClippedLowCluster` the low cluster of a clipped five-region operator.

| Removed | Replacement |
|---------|-------------|
| `exists_interval_physical_scaled_soft_reverse_residual` | `exists_interval_physical_scaled_soft_residuals`, which now gives both residuals |
| `exists_interval_physical_soft_truncation_residual` | `exists_interval_physical_scaled_soft_truncation_residual` at equal scales `t = m`; it has no lower bound on `m` |
| `exists_interval_physical_soft_reverse_residual`, `exists_interval_physical_soft_residuals` | `exists_interval_physical_scaled_soft_residuals` at equal scales `t = m` |
| `exists_five_region_physical_scaled_low_cluster` | `exists_five_region_independent_scaled_low_cluster` at threshold `t = ell` |

## Soft replacements of several regions

`HasSoftReplacements` states the simultaneous soft replacement of the outer and middle regions and
its spectral data.

| Removed | Replacement |
|---------|-------------|
| `exists_single_region_original_soft_truncation_residual` | `exists_single_region_soft_truncation_residuals`, which gives the residual on the original and on the soft window |

## Soft improving families

`HasSoftApproximants` states the approximants of the soft Hamiltonians by one tensor family, and
`HasUniformSoftFamily` the resulting improving family.

| Removed | Replacement |
|---------|-------------|
| `exists_uniform_physical_soft_filter_family` | `exists_uniform_physical_soft_improving_family`, whose conclusion contains it |
| `exists_five_region_low_energy_targets_of_residual_budget` | `exists_five_region_low_energy_targets_of_residual_budget_at_error` at `delta = 1 / 200` |

## The balanced interval tree

`FixedChildFailureLE` and `CanonicalNodeFailureLE` state the hypothesis on a parent and its two
children, and the bounds hold for one global target per interval. The canonical sampled tree is an
interval operation with independent coordinates, so the general statements apply to it.

| Removed | Replacement |
|---------|-------------|
| `root_failure_subset_iUnion_guardedIntervalFailure` | `exists_guardedIntervalFailure_of_root_failure`, the same statement for one choice |
| `pi_guardedIntervalFailure_union_le`, `intervalSamplingMeasure_guarded_failure_union_le` | `pi_iUnion_balancedIntervalMergeList_le`, for arbitrary listed events |
| `pi_balancedIntervalSpace_root_failure_le`, `intervalSamplingMeasure_root_failure_le` | `pi_balancedIntervalSpace_joint_failure_le`, whose event contains root failure |
| `balancedIntervalMergeCoordinate` | `LongIntervalIndex.coordinate` |
| `ALVV.measurableSet_guardedIntervalFailure_independentIntervalTree_of_targets` | `measurableSet_guardedIntervalFailure_independentIntervalTree`, now for one target per interval |
| `ALVV.measure_guarded_independentIntervalTree_update_le_of_targets` | `measure_guarded_independentIntervalTree_update_le`, now for an arbitrary property |
| `measurable_projectionMatrix_canonicalIntervalSamplingTree`, `dependsOn_canonicalIntervalSamplingTree` | `measurable_projectionMatrix_and_dependsOn_independentIntervalTree` for `canonicalIntervalSamplingParent` |
| `canonicalIntervalSamplingTree_update_of_length_lt`, `canonicalIntervalSamplingTree_update_parent` | `independentIntervalTree_update_of_length_lt`, `independentIntervalTree_update_parent` |
| `measurableSet_isViable_canonicalIntervalSamplingTree`, `measurableSet_guardedIntervalFailure_canonicalSamplingTree` | `measurableSet_isViable_independentIntervalTree`, `measurableSet_guardedIntervalFailure_independentIntervalTree` |
| `rankUnitaryHaar_guarded_canonicalIntervalSamplingTree_update_le` | `measure_guarded_independentIntervalTree_update_le` for `canonicalIntervalSamplingParent` |
| `ALVV.finrank_balancedIntervalSpace_canonicalWordTrimOperation_le`, `ALVV.intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le`, `ALVV.intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le` | the statements with suffix `_of_bound`, at `B = D ^ 2` |
