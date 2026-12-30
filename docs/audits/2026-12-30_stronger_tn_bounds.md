# Migration to explicit decay estimates and quadratic blocking

The table lists declarations removed from `main` and the results to use in
their place. The new statements often change parameters or conclusions.
For example, the area law supplies an explicit prefactor and decay length,
and the range hypotheses use `blockInjectivityBound`. The time cone now
carries its own nonnegative prefactor. The finite-ring theorem applies to every
positive length under uniqueness. The new rank criteria use twice the
quadratic word threshold.

The audit compares public declaration names in the changed Lean modules,
excluding private declarations. It treats declarations moved across modules
under the same name as retained. The blueprint and library now use the new
statements directly.

| Removed declaration | Replacement |
| --- | --- |
| `TNLean.MPS.AreaLaw.Hastings.exists_regionEntropy_prefix_le` | `TNLean.MPS.AreaLaw.Hastings.regionEntropy_prefix_le_of_isGapped` |
| `TNLean.MPS.AreaLaw.Hastings.exists_regionEntropy_prefix_le_with_log_constant` | `TNLean.MPS.AreaLaw.Hastings.regionEntropy_prefix_le_of_isGapped` and `TNLean.MPS.AreaLaw.Hastings.areaLawBound_le` |
| `TNLean.MPS.AreaLaw.Hastings.exists_supported_interactionAverage_approx_exp` | `TNLean.MPS.AreaLaw.Hastings.exists_supported_interactionAverage_approx` |
| `TNLean.MPS.AreaLaw.chainLRPrefactor` | `ManyBody.ChainInteraction.HasTimeCone` |
| `TNLean.MPS.AreaLaw.chainLRPrefactor_nonneg` | `ManyBody.ChainInteraction.HasTimeCone` |
| `TNLean.MPS.AreaLaw.Hastings.errorBudget_core` | `TNLean.MPS.AreaLaw.Hastings.errorBudget_cutoffs_le` |
| `TNLean.MPS.AreaLaw.Hastings.errorBudget_lightCone_le` | `TNLean.MPS.AreaLaw.Hastings.errorBudget_boundary_le` |
| `TNLean.MPS.AreaLaw.Hastings.errorBudget_twoMu_div_le` | `TNLean.MPS.AreaLaw.Hastings.errorBudget_cutoffs_le` |
| `TNLean.MPS.AreaLaw.Hastings.lemmaOneBudgetA` | `TNLean.MPS.AreaLaw.Hastings.lemmaOne_errorBudget` |
| `TNLean.MPS.AreaLaw.Hastings.lemmaOneBudgetB` | `TNLean.MPS.AreaLaw.Hastings.lemmaOne_errorBudget` |
| `TNLean.MPS.AreaLaw.Hastings.lemmaOneBudgetB_nonneg` | `TNLean.MPS.AreaLaw.Hastings.lemmaOne_errorBudget` |
| `TNLean.MPS.AreaLaw.lemmaOneConst_le_pow` | `TNLean.MPS.AreaLaw.lemmaOneConst_le` |
| `TNLean.MPS.AreaLaw.lemmaOneEndpointLength` | `TNLean.MPS.AreaLaw.lemmaOneLength` |
| `TNLean.MPS.AreaLaw.lemmaOneEndpointLength_eq` | `TNLean.MPS.AreaLaw.lemmaOneLength_div` |
| `TNLean.MPS.AreaLaw.sixteen_le_lemmaOneLength_and_le` | `TNLean.MPS.AreaLaw.eight_le_lemmaOneLength` |
| `TNLean.MPS.AreaLaw.chainLRVelocity_gapRescaling` | `TNLean.MPS.AreaLaw.chainLRVelocity_div` |
| `TNLean.MPS.AreaLaw.chainLRVelocity_sub_one_pos` | `TNLean.MPS.AreaLaw.chainLRVelocity_pos` |
| `TNLean.MPS.AreaLaw.lemmaOneEndpointLength_eq_sourceLength` | `TNLean.MPS.AreaLaw.lemmaOneLength_eq_sourceLength` |
| `TNLean.MPS.AreaLaw.two_mul_lemmaOneEndpointLength_le_sourceLength` | `TNLean.MPS.AreaLaw.lemmaOneLength_eq_sourceLength` |
| `TNLean.MPS.AreaLaw.Hastings.exists_regionEntropy_prefix_le_printed` | `TNLean.MPS.AreaLaw.Hastings.regionEntropy_prefix_le_printed` |
| `TNLean.MPS.AreaLaw.Hastings.exists_regionEntropy_prefix_le_source` | `TNLean.MPS.AreaLaw.Hastings.regionEntropy_prefix_le_source` |
| `TNLean.MPS.AreaLaw.exists_norm_inner_mul_sub_le` | `TNLean.MPS.AreaLaw.norm_inner_mul_sub_le_of_isGapped` |
| `TNLean.MPS.AreaLaw.exists_projectorFactorization_posSemidef_source` | `TNLean.MPS.AreaLaw.exists_projectorFactorization_posSemidef_endpoint` |
| `TNLean.MPS.AreaLaw.exists_projectorFactorization_source` | `TNLean.MPS.AreaLaw.exists_projectorFactorization_endpoint` |
| `TNLean.MPS.AreaLaw.exists_isFactorizationAt_sqrt_decay` | `TNLean.MPS.AreaLaw.Hastings.exists_isFactorizationAt_of_sqrt_decay` |
| `TNLean.MPS.AreaLaw.exists_projectorFactorization_div` | `TNLean.MPS.AreaLaw.exists_projectorFactorization_pow` |
| `TNLean.MPS.AreaLaw.lemmaOneConst_nonneg` | `TNLean.MPS.AreaLaw.one_le_lemmaOneConst` |
| `TNLean.MPS.AreaLaw.lemmaOneSqrtA` | `TNLean.MPS.AreaLaw.lemmaOneConst` |
| `TNLean.MPS.AreaLaw.lemmaOneSqrtB` | `TNLean.MPS.AreaLaw.lemmaOneConst` |
| `TNLean.MPS.AreaLaw.Hastings.exists_relent_of_isGapped` | `TNLean.MPS.AreaLaw.Hastings.relent_of_isGapped` |
| `TNLean.MPS.AreaLaw.exists_entropy_le_of_overlap_schmidtRank_mixture` | `TNLean.MPS.AreaLaw.entropy_le_of_overlap_schmidtRank_mixture_of_isGapped` |
| `TNLean.MPS.AreaLaw.Hastings.exists_isOpenMPS_norm_sub_sq_le_of_isGapped` | `TNLean.MPS.AreaLaw.Hastings.isOpenMPS_norm_sub_sq_le_of_isGapped` |
| `TNLean.MPS.AreaLaw.Hastings.exists_isOpenMPS_norm_sub_sq_le_of_isGapped_endpoint` | `TNLean.MPS.AreaLaw.Hastings.isOpenMPS_norm_sub_sq_le_of_isGapped_endpoint` |
| `TNLean.MPS.AreaLaw.exists_renyiEntropy_le_of_overlap_schmidtRank_mixture` | `TNLean.MPS.AreaLaw.renyiEntropy_le_of_overlap_schmidtRank_mixture_of_isGapped` |
| `TNLean.MPS.AreaLaw.exists_renyiEntropy_le_of_overlap_schmidtRank_mixture_of_one_lt` | `TNLean.MPS.AreaLaw.renyiEntropy_le_of_overlap_schmidtRank_mixture_of_one_lt_of_isGapped` |
| `TNLean.MPS.AreaLaw.Hastings.exists_isOpenMPS_norm_sub_sq_le_of_isGapped_source` | `TNLean.MPS.AreaLaw.Hastings.isOpenMPS_norm_sub_sq_le_of_isGapped` |
| `TNLean.MPS.AreaLaw.Hastings.exists_relent_of_isGapped_source` | `TNLean.MPS.AreaLaw.Hastings.relent_of_isGapped` |
| `TNLean.MPS.AreaLaw.exists_entropy_le_of_overlap_schmidtRank_mixture_source` | `TNLean.MPS.AreaLaw.entropy_le_of_overlap_schmidtRank_mixture_of_isGapped` |
| `TNLean.MPS.AreaLaw.exists_renyiEntropy_le_of_overlap_schmidtRank_mixture_of_one_lt_source` | `TNLean.MPS.AreaLaw.renyiEntropy_le_of_overlap_schmidtRank_mixture_of_one_lt_of_isGapped` |
| `TNLean.MPS.AreaLaw.exists_renyiEntropy_le_of_overlap_schmidtRank_mixture_source` | `TNLean.MPS.AreaLaw.renyiEntropy_le_of_overlap_schmidtRank_mixture_of_isGapped` |
| `MPTensor.CanonicalFormData.exists_positive_wordTupleSpanTop_succ_le_three_bondDim_pow_five` | `MPTensor.CanonicalFormData.wordTupleSpanTop_of_blockInjectivityBound_le` |
| `MPTensor.CanonicalFormData.ker_parentHamiltonian_eq_of_three_bondDim_pow_five_le` | `MPTensor.CanonicalFormData.ker_parentHamiltonian_eq_of_blockInjectivityBound_lt` |
| `MPSTensor.eventually_length_lt_twelve_mul_sq` | `MPSTensor.eventually_length_lt_twice_wordSpanBound` |
| `MPSTensor.length_lt_twelve_mul_sq_of_not_tensorRankLE` | `MPSTensor.length_lt_twice_wordSpanBound_of_not_tensorRankLE` |
| `MPTensor.IsCanonicalForm.exists_parentChainInteraction_gap_of_three_bondDim_pow_five_le` | `MPTensor.IsCanonicalForm.exists_parentChainInteraction_gap_of_blockInjectivityBound_lt` |
| `MPTensor.IsCanonicalForm.exists_parentRingInteraction_gap_of_three_bondDim_pow_five_le` | `MPTensor.IsCanonicalForm.exists_parentRingInteraction_gap_of_blockInjectivityBound_lt` |
| `MPSTensor.exists_uniform_bondOne_ground_family_of_prime_length_bound` | `MPSTensor.uniform_bondOne_ground_family_of_finite_ring` |
| `MPTensor.IsCanonicalForm.exists_parentInteraction_gap_of_three_bondDim_pow_five_le` | `MPTensor.IsCanonicalForm.exists_parentInteraction_gap_of_blockInjectivityBound_lt` |
| `MPSTensor.eventually_fixed_mps_or_prime_length_bound` | `MPSTensor.eventually_fixed_mps_or_quadratic_length_bound` |
| `MPSTensor.exists_normal_eventual_ground_data_of_prime_length_bound` | `MPSTensor.exists_normal_eventual_ground_data_of_length_bound` |
