# Long proofs in `LowEnergyAlgorithm/{DegenerateGround,LowDensity,Truncation}`

An audit of the proofs of at least 80 lines in these three directories of
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/`. No statement of a cited theorem changes. One auxiliary
lemma gains a conclusion that its proof already had (below).

## Shortened

| Proof | Change |
|---|---|
| `viable_factorD_sampling_failure_le_exp` (`FactorDMacroStep`) | the failure exponent is QICLean `Real.viable_node_sampling_failure_le_exp`, with `Q ≤ D² s ≤ D¹² s⁶`; 107 lines → 37; the private `real_log_le_half` goes with it |
| `exists_dg_affine_filter_trim_ritz_output`, `exists_physical_same_root_polynomial_refinement` | `‖H‖ - μ ≤ L + 1` is the new `nonneg_and_norm_hamiltonian_sub_le_of_mem_spectrum` (`PhysicalGroundReference`); the private `norm_bond_hamiltonian_le` is gone |
| `dg_reference_bond_le_rpow` (through `mul_rpow_seven_eighths_le`) | `x^{1/8} y^{7/8} ≤ x + y` is Mathlib's weighted AM-GM `Real.geom_mean_le_arith_mean2_weighted`; the private `rpow_one_eighth_seven_eighths_le_add` is gone |
| `flat_ground_same_root_ritz_exact` | the bond bound `q^L` is `isOpenMPS_of_internal_cutMatrix_rank_le` with QICLean `ManyBody.cutRank_le_pow_card` |
| `gap_le_two_of_isFrustrationFree` | the bond count is QICLean `ManyBody.card_filter_mem_bond_le_two` |
| `rawChebyshev_single_operator_root_closeness` | the filtered image is `nativeFullIntervalSpace_filter_image` |
| `exists_uniform_bandwidth_low_density_fixed_cut_approximation` | one `obtain` instead of projections; `simpa`/`rwa` instead of `Eq.mp` transports |
| `exists_five_region_independent_scaled_low_cluster`, `exists_five_region_physical_low_energy_closeness`, `exists_five_region_independent_low_energy_targets_of_residual_budget_at_error` | positivity of the clipped operators is a conclusion of `exists_five_region_independent_truncation_residual`, whose proof already obtained it, instead of three re-derivations |
| `exists_five_region_physical_low_energy_closeness` | the eigenvector equation is QICLean `Matrix.IsHermitian.toEuclideanCLM_eigenvectorBasis`; one perturbation bound for both orientations |

## Not a special case of a low-density theorem

No theorem of `DegenerateGround` is now a special case of a `LowDensity` theorem and still proved
separately. The DG theorems derived from LD ones in #11566 and #11571 are corollaries already.
For the filter-and-trim output, see `docs/audits/2026-12-25_inhomogeneous_shortening.md`.

## Read and not shortened

- `exists_sampleOnce_effective_length_polynomial_bounds`: already factored into helpers; the rest
  is monotonicity glue.
- `interleaved_single_base_sample_and_accuracy_bounds`, `interleaved_single_base_threshold_width_bounds`,
  `exists_interleaved_single_base_output_polynomial_bound_with_constants`: explicit-constant
  chains, each step needed, or a thin wrapper.
- `prod_binary_failure_physical_dg_sampleOnce_step`, `physical_dg_sampleOnce_fixed_child_failure`,
  `exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le_with_words`,
  `exists_physical_dg_canonical_sampleOnce_printed_node_tree_ritz`,
  `exists_physical_dg_automatic_same_candidate_refinement`: instantiation glue.
- `pi_rankUnitaryHaar_dgFactorDMacroLoop_failure_le`: a union bound by induction.
- `clog_add_one_mul_sub_beta_le`: the explicit power-of-20 domination is needed.
- `exists_physical_ground_reference_trimming_profile`, `exists_physical_ground_reference_polynomial`,
  `exists_physical_ground_isOpenMPS_reference_subspace`,
  `exists_physical_dg_designated_isOpenMPS_approximation`,
  `exists_accuracy_physical_interval_family_and_bootstrap`: short reductions. Four of them repeat
  the gap-window step (two window equalities and `log (1 + g/2) ∈ [0, 1]`), about 4 lines each.
- `exists_uniform_bandwidth_low_density_filter_parameters`,
  `log_uniform_bandwidth_filter_count_half_step`,
  `exists_uniform_bandwidth_sharp_approximation_parameters`, `affine_ratio_bounds`: constants in the
  statement, tight scalar chains.
- `isCloseTo_fullIntervalFilterTrimIterate_affine`: the induction is all calls.
- `norm_starProjection_sub_trimProj_le`: a bespoke Cauchy–Schwarz and splitting argument.
- `rankUnitaryHaar_soft_ld_node_failure_le`,
  `exists_soft_ld_printed_node_tree_raw_chebyshev_source_buffer_high_prob`,
  `exists_uniform_bandwidth_raw_chebyshev_root_refinement_orthonormal_ritz_output`: sequential
  lemma applications.
- `exists_chain_no_orthonormal_full_window_energy_le`: a concrete counterexample.
- `exists_regional_ground_energy_bound`, `exists_single_region_hard_truncation_spectral_comparison`,
  `exists_interval_physical_scaled_soft_residuals`: no repeated block.
- `exists_uniform_bandwidth_low_density_probability_entropy`,
  `exists_uniform_bandwidth_low_density_minimum_dimension_capped`,
  `exists_uniform_bandwidth_regional_low_density_family`: bespoke bootstrap and dyadic bookkeeping.

## Second pass

| Change | Effect |
|---|---|
| `spectralSpanLE_ne_bot_nonneg` and `spectralSpanLE_eq_bot_of_lt_minEigenvalue` (namespace `TNLean.MPS.AreaLaw.ALVV`) are now `Matrix.IsHermitian.spectralSpanLE_minEigenvalue_add_ne_bot` and `Matrix.IsHermitian.spectralSpanLE_eq_bot_of_lt_minEigenvalue` in `TNLean/Algebra/MinEigenvalueOrder.lean` | same statements; five inline copies go (`UniformBandwidthLowDensity` twice, `DGMixedEntropy`, `RegionalEnergyRecursion`, `SoftParentEnergy`) |
| `exists_consecutive_regional_truncation_residual` and `exists_five_region_independent_truncation_residual` also conclude `B t T ≤ B t ∅`, which their proofs had | `exists_single_region_hard_truncation_residuals` and `exists_three_bulk_hard_truncation_good_projector` (since replaced by `exists_hard_truncation_good_projector`) take it instead of re-deriving it |
| `Real.one_le_log_scale` | replaces the `1 ≤ u` derivations in four parameter lemmas of `LowDensity` |

The other `1 ≤ u` derivations use a scale of another shape (two or three logarithms), or keep the
logarithm bounds for later steps, so the citation saves nothing there.

`TNLean/Algebra/MinEigenvalueOrder.lean` speaks only of Hermitian matrices, so the whole file
belongs to QICLean; it moves there at the next QICLean update.

## `ImprovingFamily`

| Proof | Change |
|---|---|
| `fourthOrder_residual_le_of_scale` | three `calc` blocks become `linarith only` over the products they bound |
| `fourthOrder_cluster_order_and_bond_of_scale` | `x / (1 + x) ≤ log (1 + x)` is Mathlib's `Real.le_log_one_add_of_nonneg` |
| `softLDTree_window_scalar_bounds` | one nonnegativity lemma for the three residual terms; the eight closing bullets become one `linarith only` |
| `soft_ld_tree_window_closeness_and_viability` | the `let` block and `change` lines that restate unified terms are gone |
| `exists_uniform_soft_parameters` | the bond-dimension bounds are `Nat.mul_le_mul` and `Nat.pow_le_pow_left` terms |
| `exists_chebyshev_nested_word_viability_aux`, `exists_sharp_regional_family_of_scalar_budgets` | `obtain` instead of projection and `.elim` chains |

Read and not shortened: `fourthOrder_scalar_calibration_of_scale` and the rest of
`fourthOrder_cluster_order_and_bond_of_scale` (explicit-constant chains, for the polynomial-growth
tactic once it lands), `exists_long_interval_fourthOrder_soft_ld_word_family`,
`exists_regional_improving_mpo_family`, `exists_efficient_gapped_agsp` and
`hasSoftApproximants_of_minima` (instantiation glue), and
`exists_five_region_independent_low_energy_targets_of_residual_budget_at_error` (already factored;
its two perturbation calls take different arguments).

## `EnergyEstimate`

The cost files are left to the rewrite of the cost estimates. No statement and no conclusion
changes; the counterexample files keep their statements.

| Proof | Change |
|---|---|
| `exists_soft_parent_structure` | the unit-vector norm is QICLean `EuclideanSpace.norm_toLp_eq_one_of_star_dotProduct`; the eigenvector equation is `congrArg (WithLp.toLp 2)`; the final product bound is `gcongr` |
| `exists_native_soft_parent_energy_bound` | one private `mulVec_eq_add_smul_of_sub_smul_one` for two identical shifts; one membership term for the support chain |
| `exists_native_soft_word_compressed_energy_estimate_of_precision` | transports become `▸` and `rwa` |
| `exists_native_regional_compressed_energy_estimate` | the placed lower bound is QICLean `ManyBody.posSemidef_place` and `ManyBody.place_apply_cutEquiv_symm` |
| `eigenvalues_last_eq_leastCompressedEnergy`, `regionalEnergyChain_norm_gt` | `re ⟪y, A y⟫ ≤ ‖A‖ ‖y‖²` is QICLean `ContinuousLinearMap.re_inner_apply_le_mul_norm_sq` |
| `exists_soft_word_node_energy_update_of_precision` | an unused hypothesis and two inlined steps |
| `restrictedEnergyCounterexample_soft_gt_half`, `_spectral_properties`, `_approx_gt_half` | the diagonal operator norm is Mathlib's `Matrix.l2_opNorm_diagonal`; shorter `calc` and diagonal rewriting |
| `IsRegionalEnergyOperator.exists_compressed_energy` | `norm_sub_le` and one closing term |

Read and not shortened: `middle_soft_parent_cap` (compact), the `change` steps of
`exists_soft_parent_structure` (the unfolded forms do not unify), the explicit constants such as
`768 (1 + log 12) + 4 ell + 14 ≤ D` (for the polynomial-growth tactic),
`regionalEnergyChain_spectral_properties` (case analysis), the recursion proofs in
`BalancedRegionalEnergy` and the wrapper `exists_native_soft_word_compressed_energy_estimate`. The
same unit-vector step recurs in `SoftTruncation/SoftFamilyResiduals.lean`, outside this pass.

## Left for later

- `affine_diagonal_spectral_properties` would follow from QICLean
  `Submodule.commute_starProjection_spectralSpanLE` once that lemma takes an arbitrary eigenvalue
  function. That is a QICLean change.

## Cost estimates and `IsExpBigO`

The list of cost and parameter estimates, with their constants and whether their users need the
values, was sent to the coordinating session for the rewrite of the cost estimates. In summary:

- **Values needed:** every parameter definition (`dgReferenceBond`, `dgStep3TargetCloseness`,
  `dgAffineRefinement*`, `dgMacroSampleSize`, `ldAffineRefinement*`, `uniformLDBasisLogBound`,
  `ldOutputAccuracy`, `rawChebyshevRefinedOutputBond`, …), which the query programs compute
  with. The same holds for the absorption lemmas that compare with them (`interleaved_single_base_*`,
  `viable_factorD_sampling_failure_le_exp`, `softLDTree_count_ge_pow_twenty`, …).
- **Constant existential, exponent used:** `dg_reference_bond_le_rpow` and
  `inv_dgStep3TargetCloseness_le_poly`. `IsExpBigO` would hide the exponents, which the
  polynomial envelopes in `QueryProgram` use.
- **Constant existential, numbers restated by the one user:**
  `exists_interleaved_single_base_output_polynomial_bound_with_constants`,
  `exists_uniform_bandwidth_ld_tree_reference_bond_log_bound`,
  `exists_uniform_bandwidth_low_density_filter_parameters`,
  `exists_uniform_bandwidth_sharp_approximation_parameters`,
  `exists_independent_truncation_threshold_constant`, `refined_bond_polynomial_and_log_le`.
- **Existence only:** `exists_physical_ground_reference_polynomial`,
  `exists_physical_same_root_polynomial_refinement`,
  `exists_independent_physical_dg_cluster_parameters`, `exists_five_region_dg_cluster_parameters`.
  The last three are blueprint results with no Lean users.
