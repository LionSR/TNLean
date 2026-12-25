# The assertions of arXiv:1602.08828 against the library

Every mathematical assertion of Arad, Landau, Vazirani and Vidick, *Rigorous RG algorithms and
area laws for low energy eigenstates in 1D* (arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`), was
compared with a Lean signature of TNLean or QICLean: the numbered statements, the introduction,
the remarks, the discussion and the appendix. The first column of each table gives source lines.

**How far this was checked.** One reading. The source was read in full; for the numbered statements
the signatures were opened, for some definitions and remarks only the name and docstring. Every
declaration named here was looked up in the compiled environment. An entry called missing means
that a search by keywords and by source lines found nothing. "(s)" marks work estimated at a few
hundred lines or fewer; the estimates are untested. "(by hand)" marks a claim of this file with no
Lean proof.

**What is counted.** An assertion made in several places is counted once, at its precise form.
A numbered statement with several conclusions is counted by conclusion. Steps inside proofs are
listed only when they are false or are used elsewhere. Results quoted from other papers, open
questions and expectations are not counted.

| Lines | Subject | Proved | Narrower | Missing | False, corrected | Imprecise |
|---|---|---|---|---|---|---|
| 150–412 | introduction | 4 | 1 | 1 | 0 | 3 |
| 425–697 | viable sets and their operations | 12 | 0 | 1 | 3 | 0 |
| 700–771 | overview | 3 | 1 | 0 | 0 | 0 |
| 776–1008 | Chebyshev operator and hard truncation | 15 | 0 | 0 | 2 | 0 |
| 1010–1128 | existence of good operators, area laws | 4 | 4 | 0 | 2 | 0 |
| 1137–1334 | soft truncation, cluster expansion, Chebyshev as MPO | 9 | 0 | 3 | 5 | 0 |
| 1340–1609 | efficient operators | 7 | 1 | 3 | 4 | 1 |
| 1612–1881 | algorithms | 8 | 4 | 1 | 2 | 3 |
| 1883–1902 | discussion | 2 | 1 | 0 | 0 | 0 |
| 1918–2118 | appendix | 5 | 0 | 0 | 1 | 0 |
| | total | 69 | 12 | 9 | 19 | 7 |

"False, corrected" means that the printed form fails; the remark names the paper-gap note, and
the declaration is the corrected statement or the refutation.

## What the comparison looked at

- **Regimes.** (DG) is stated with the least and a second spectral value and the gap between them,
  (LD) with an arbitrary Hamiltonian and the dimension of its spectral subspace, (FF) with a gap on
  the orthogonal complement of the kernel. No theorem assumes one regime where the source assumes
  another; the family for (FF) does not assume a unique ground state.
- **Constants.** In the area laws one constant precedes the length, the local dimension, the
  interaction and the gap. In the running-time theorems the constants depend on the local dimension
  and the gap, as the source says of its own estimates.
- **Accuracy and degeneracy.** The area laws hold for every δ in (0, 1] and without a bound on r.
  The algorithms take 1/δ and r polynomial in n.
- **Probability.** "With high probability" is the measure of a Borel set of Haar unitaries, one for
  every node of the tree, strictly above 1 − 1/n.
- **Chain.** Open, as in the source.
- **Short chains.** The area laws hold for every length. The (LD) family and the three algorithms
  need n ≥ 2, where 1/log n and 1 − 1/n have content, and the algorithms need d ≥ 2.

## Narrower: the causes

1. **Gaps above one.** Six of the entries, marked "gap", have the single cause that γ enters as
   min(γ, 1). This matters only for r ≥ d, since otherwise γ ≤ 1; the loss is a factor at most
   1 + log r / log d in the exponent. Open note `alvv16_approximation_parameters`.
2. **Running times.** Every cost is a declared upper bound for each query, not derived from a count
   of matrix multiplications; "declared cost" and "cost model" below refer to this. Open notes
   `alvv16_cost_model` and, for frustration-free chains, `alvv16_unique_ground_state_tree`. The
   second also covers the exponent n^{1+o(1)}M(n), the accuracy beyond polynomial and the start of
   the tree from blocks instead of single sites.
3. **Conditions the source does not state:** [732] (`alvv16_approximation_parameters`) and [351]
   (no note).

## Refutations proved only on paper

These notes contain a refutation that is not in Lean: the enlargement of the low-energy space
[1203] of Lemma `lem:exp-approx` (`alvv16_soft_truncation_energy_estimate`), and, for
Theorem `thm:cluster-approx` [1284], which is refuted in Lean, the example showing that a cutoff
counting labels does not repair it for terms without a sign (`alvv16_cluster_approximation`).

## Introduction [150–412]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 212, 1869 | the low-density algorithm runs in time n^{O(log n)} | imprecise | the theorem gives e^{Õ(log³ n)}; the abstract is not supported by the body |  |
| 216, 289, 1829 | the frustration-free algorithm runs in time Õ(nM(n)) | imprecise | the theorem gives n^{1+o(1)}M(n) |  |
| 288 | matrix product states for a basis of a good approximation, under (DG) and under (LD) | proved |  | `TNLean.MPS.AreaLaw.exists_physical_dg_orthonormal_mps_basis`, `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_orthonormal_mps_basis` |
| 288 | bond polynomial in r and n and exponential in 1/γ under (DG) | proved |  | `TNLean.MPS.AreaLaw.exists_physical_dg_designated_isOpenMPS_approximation` |
| 288 | the same with 1/η under (LD) | imprecise | Theorem al-ld has the margin μ, not η, and its Õ hides powers of log log n, so the bond is n^{polyloglog n} |  |
| 293 | gapped frustration-free chains whose ground space grows linearly in n | proved | the term \|10⟩⟨10\| on every bond: n+1 ground states and gap 1 | `TNLean.MPS.AreaLaw.sortedWordChain_properties` |
| 339 | sampling keeps the ratio of dimension and overlap to first order | proved |  | `Submodule.exists_isViable_randomSubspace` |
| 351 | MERGE without trimming gives n^{O(log n)} | narrower | the bond dimension, when the factor lost at one merge is polynomial in n; the running time is not counted | `TNLean.MPS.AreaLaw.ALVV.isOpenMPS_balancedIntervalSpace_untrimmed` |
| 397 | time 2^{O(1/γ²)}n^{1+o(1)}M(n), explicit in the gap | missing | the constants depend on γ without a stated rate |  |

## Viable sets and their operations [425–697]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 433 | viable sets | proved |  | `Submodule.IsViable` |
| 447 | the unit ball of S_ext projects onto a set containing the ball of radius 1−δ in T | proved | scale the next lemma | `Submodule.IsCloseTo.exists_mem_starProjection_eq_and_norm_sq_le` |
| 449 | Lemma l:2 | proved |  | `Submodule.IsCloseTo.exists_mem_starProjection_eq_and_norm_sq_le` |
| 458 | X ≥ Y ≥ 0 implies range Y ⊆ range X | proved | stated for kernels | `LinearMap.IsPositive.ker_le_of_le` |
| 459 | if PQP ≥ cP, every unit v in ran P is, up to a factor of modulus ≥ c, the projection of a unit vector of ran Q | proved | normalize Lemma l:2 | `Submodule.IsCloseTo.exists_mem_starProjection_eq_and_norm_sq_le` |
| 469 | closeness, mutual closeness | proved |  | `Submodule.IsCloseTo`, `Submodule.isCloseTo_iff` |
| 484 | robustness, for closeness and for viability | proved | viability is closeness of S⊗H_B | `Submodule.IsCloseTo.trans` |
| 500 | tensoring | proved |  | `Submodule.IsViable.tensorProd_of_factor_splits` |
| 532 | random sampling | false, corrected | the net needs exponent 2r in complex dimension r (`alvv16_random_sampling_net_count`); corrected | `Submodule.unitaryHaar_not_isViable_randomSubspace_le`, `Submodule.exists_isViable_randomSubspace` |
| 543 | concentration of a random projection | proved |  | `Submodule.unitaryHaar_norm_sq_starProjection_randomSubspace_le` |
| 570 | spectral AGSP | false, corrected | strict cutoffs do not give error reduction, and the Chebyshev operator is not positive (`alvv16_spectral_projector_boundary`, `alvv16_chebyshev_filter_positivity`); closed cutoffs, no positivity | `Submodule.IsSpectralProjector` |
| 597 | error reduction | false, corrected | same boundary; corrected | `Submodule.IsViable.spectralProjector` |
| 642 | trimming | proved |  | `Entropy.trimSubspace` |
| 660 | viability after trimming, with √(ℓbs)ξ | proved | the proof loses a constant, the statement holds (`alvv16_trimming_constant`) | `Entropy.isCloseTo_prodExt_trimSubspace_printed` |
| 663 | Schmidt ranks at most s/ξ² | proved |  | `Entropy.schmidtRank_cutVector_trimmed_le` |
| 663 | computed in time O(ℓM(dsq)) | missing | a declared cost, not derived |  |

## Overview [700–771]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 705 | a trade-off D^cΔ < 1/2 with c large suffices | proved | c = 29 | `Submodule.exists_isViable_finrank_lt_of_pow_mul_lt_half` |
| 722 | amplification: smaller dimension at the same viability | proved |  | `Submodule.exists_isViable_finrank_le_half` |
| 724 | hence a viable set of dimension q₀, and approximation of every vector of T with Schmidt rank ≤ q₀ | proved |  | `Submodule.exists_isViable_finrank_lt_of_bootstrap`, `Submodule.IsViable.exists_unit_mem_prodExt_schmidtRank_le` |
| 732 | amplification from (q, δ) to (√q, δ/2) | narrower | under explicit conditions, where the source names none; a fixed operator covers only q ≲ δ(1−δ)²/(128 D⁴Δ) | `Submodule.exists_isViable_finrank_sq_le` |

## Chebyshev operator and hard truncation [776–1008]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 778 | P_k(H) keeps the ground space and contracts above the gap | proved |  | `Submodule.exists_isSpectralProjector_chebyshev` |
| 825 | item 1, eigenvectors of K | proved | part of the definition | `Submodule.IsSpectralProjector` |
| 826 | item 2, P_k ≥ 1 below η₀ and P_k(η₀) = 1 | proved |  | `TNLean.MPS.AreaLaw.ALVV.exists_two_window_chebyshev_spectral_projector` |
| 827 | item 2, slope near η₀ | false, corrected | `alvv16_chebyshev_near_ground_slope`; corrected slope | `Submodule.exists_isSpectralProjector_chebyshev_one_sub_le` |
| 828 | item 3, contraction above η₁ | proved |  | `TNLean.MPS.AreaLaw.ALVV.exists_two_window_chebyshev_spectral_projector` |
| 829 | item 4, Schmidt rank B̃^{O(k)} in the bulk | proved | with (B̃+2)^{k+1}; for B̃ = 1 the printed bound is 1 and fails for commuting terms on the two sides (by hand) | `TNLean.MPS.AreaLaw.ALVV.exists_two_window_chebyshev_spectral_projector` |
| 831 | item 5, (dk)^{O(ℓ+k/ℓ)} at the two cuts | proved |  | `TNLean.MPS.AreaLaw.operatorSchmidtRank_aeval_two_window_le_pow` |
| 840 | the three facts on T_k | proved | two are in Mathlib | `Polynomial.Chebyshev.half_exp_sqrt_le_eval_T` |
| 855 | for k = Θ(ℓ²) the rank is (dk)^{O(√k)} | proved |  | `TNLean.MPS.AreaLaw.ALVV.exists_two_window_chebyshev_projector_degree_sq` |
| 903 | ξ = e^{(t−η)/8+24} | false, corrected | sign of the exponent (`alvv16_hard_truncation_windows`) |  |
| 908 | residuals of the hard truncation on both low-energy spaces | proved | with explicit constants and t ≥ η+3b+1 | `ManyBody.Interaction.exists_region_hard_truncation_spectral_comparison` |
| 910 | comparison of the low eigenvalues | proved |  | `ManyBody.Interaction.exists_region_hard_truncation_spectral_comparison` |
| 933 | ground energy | proved |  | `ManyBody.Interaction.exists_region_hard_truncation_spectral_comparison` |
| 944 | two-sided closeness with η′ | proved | explicit η′ | `ManyBody.Interaction.exists_region_hard_truncation_spectral_comparison` |
| 982 | one H̃ for every η₀ < η₁, with D and Δ | proved | for every division into three contiguous regions, short or empty ones included | `TNLean.MPS.AreaLaw.ALVV.exists_hard_truncation_good_projector` |
| 987 | closeness of ε₀, ε₁ | proved | exponent t−η with η ≥ ε₁−ε₀ | `TNLean.MPS.AreaLaw.ALVV.exists_hard_truncation_good_projector` |
| 990 | closeness of the low-energy spaces | proved | with the constants of the previous theorem | `TNLean.MPS.AreaLaw.ALVV.exists_hard_truncation_good_projector` |

## Existence of good operators, area laws [1010–1128]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 1010 | Theorem t:ais (DG) | narrower | gap: γ enters as min(γ,1) | `TNLean.MPS.AreaLaw.ALVV.exists_efficient_gapped_agsp` |
| 1027 | Theorem t:aisgapless (LD) | proved | n ≥ 2 | `TNLean.MPS.AreaLaw.ALVV.exists_efficient_low_density_agsp` |
| 1052 | area law (DG): Schmidt rank at a cut | narrower | gap | `TNLean.MPS.AreaLaw.exists_physical_dg_interval_normalized_approximation`, `TNLean.MPS.AreaLaw.ALVV.exists_physical_dg_interval_normalized_approximation_uncapped` |
| 1054 | area law (DG): matrix product state | narrower | gap | `TNLean.MPS.AreaLaw.exists_physical_dg_designated_isOpenMPS_approximation` |
| 1056 | area law (DG): entropy | narrower | gap | `TNLean.MPS.AreaLaw.exists_physical_dg_interval_entropy_bound`, `TNLean.MPS.AreaLaw.ALVV.exists_physical_dg_interval_entropy_bound_uncapped` |
| 1062 | bootstrap (DG) for J ⊆ {1,…,n} | false, corrected | false for sets that are not intervals (`alvv16_bootstrap_constants`); proved for intervals, with min(γ,1) | `TNLean.MPS.AreaLaw.exists_physical_interval_viable_subspace`, `ManyBody.not_exists_uniform_bootstrap_dim_bound_arbitrary_subset` |
| 1097 | area law (LD): Schmidt rank at a cut | proved |  | `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_fixed_cut_approximation` |
| 1099 | area law (LD): matrix product state | proved |  | `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_single_vector_approximation` |
| 1101 | area law (LD): entropy | proved |  | `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_regional_entropy` |
| 1107 | bootstrap (LD) for J ⊆ {1,…,n} | false, corrected | the same example, with η = 1/2; proved for intervals | `TNLean.MPS.AreaLaw.exists_uniform_bandwidth_low_density_minimum_dimension` |

## Soft truncation, cluster expansion, Chebyshev as MPO [1137–1334]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 1167 | \|h(x)−x\| ≤ (t/t′)(x/t)^{t′} | proved |  | `Real.softTruncation_bounds` |
| 1167 | \|h(x)\| ≤ t log t′ | false, corrected | fails for t′ = 1; t(1+log t′) (`alvv16_soft_truncation_log_bound`) | `Real.softTruncation_bounds` |
| 1197 | H̃ ≤ H | proved |  | `TNLean.MPS.AreaLaw.ALVV.exists_single_region_soft_truncation_residuals` |
| 1199 | energies of eigenvectors of H and H̃ | false, corrected | `alvv16_soft_truncation_energy_estimate`; replaced by residuals on spectral subspaces | `TNLean.MPS.AreaLaw.exists_softTruncation_energy_defect_gt`, `TNLean.MPS.AreaLaw.exists_interval_physical_scaled_soft_residuals` |
| 1201 | H̃ has a gap between γ/2 and 2γ when t = Ω(1/γ) | proved | without the false energy estimate [1199]. For a ground energy of multiplicity r > 1 the r lowest eigenvalues may split, by at most γ/4; for γ > 1, which needs r ≥ d, the condition is t ≥ C(γ + 1/γ) | `TNLean.MPS.AreaLaw.exists_softHamiltonian_spectral_gap`, `TNLean.MPS.AreaLaw.exists_softHamiltonian_cluster_gap` |
| 1203 | closeness of the low-energy spaces, η′−η = O(((η+10)/t)^{t′−1}/(t′√δ)) | false, corrected | `alvv16_soft_truncation_energy_estimate`: no constant is uniform in t′ (by hand; a factor K^{t′} is not excluded). Proved with an exponential error for t = 3t′ | `TNLean.MPS.AreaLaw.exists_interval_physical_scaled_soft_low_energy_closeness` |
| 1262 | MPO for H̃ of bond poly(t′2^{t′}n/ξ) | proved |  | `TNLean.MPS.AreaLaw.ALVV.exists_softTruncatedHamiltonian_mpo_scaleFree` |
| 1264 | constructed in time polynomial in its size | missing | declared cost |  |
| 1273 | e^{−βH} = Σ_w f(w) | proved |  | `ClusterExpansion.hasSum_words_clusterPart` |
| 1284 | error of the truncated cluster expansion | false, corrected | needs a lower bound of H, 2(e^β−1) in place of e^β−1, and r−1 in the exponent, since r sites carry r−1 terms; the later use is not affected: with r+1 for r and the corrected constant the bond dimension stays polynomial (`alvv16_cluster_approximation`) | `TNLean.MPS.AreaLaw.printed_cluster_approximation_lt_error`, `TNLean.MPS.AreaLaw.exists_mpo_cluster_approximation` |
| 1298 | M_r(H) has bond ≤ r²d^r | proved | support means the union of the edges; for the set of sites on which h_w acts nontrivially it is false | `TNLean.MPS.AreaLaw.operatorSchmidtRank_cluster_truncation_all_cuts_le`, `TNLean.MPS.AreaLaw.not_exists_mpo_physicalSupportTruncatedExp_le` |
| 1301 | computed in time nd^{O(r)} | missing | the tensor is explicit, its cost is not counted | `TNLean.MPS.AreaLaw.explicitClusterMPOTensor` |
| 1316 | D² ≤ (dk)^{O(ℓ+k/ℓ)} operators A_i | proved |  | `TNLean.MPS.AreaLaw.exists_common_physical_aeval_mpo_family_fin` |
| 1316 | each of bond B̃^k | false, corrected | (B̃+2)^k; the printed bond is false for every B̃ ≥ 2 (`alvv16_chebyshev_middle_bond`) | `TNLean.MPS.AreaLaw.exists_common_physical_aeval_mpo_family_fin`, `TNLean.MPS.AreaLaw.not_alvv_prop57_middle_bond_pow_for_bond_ge_two` |
| 1316 | in time nD²B̃^{O(k)} | missing | declared cost |  |
| 1317 | without knowledge of η₀, η₁ | proved | one family for all polynomials of degree ≤ k | `TNLean.MPS.AreaLaw.exists_common_physical_aeval_mpo_family_fin` |
| 1319 | the B_i as MPOs when H_L and H_R are MPOs | proved | bond at most d^{2ℓ}(B̃+2)^{k+1}; the source prints no bound; the time to compute them is not counted | `TNLean.MPS.AreaLaw.exists_common_physical_aeval_mpo_family_exterior` |

## Efficient operators [1340–1609]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 1364 | (DG): operators A_i of bond n^{Õ(γ⁻²)} | narrower | gap | `TNLean.MPS.AreaLaw.ALVV.exists_efficient_gapped_agsp` |
| 1365 | (DG): bounded operator H̃_M with energy within 1/2 | false, corrected | must be centred at the estimate (`alvv16_soft_regional_energy_centering`); norm ≤ 144 | `TNLean.MPS.AreaLaw.ALVV.exists_efficient_gapped_agsp` |
| 1367 | (DG): time n^{Õ(γ⁻²)} | missing | declared cost |  |
| 1428 | (LD): operators A_i of bond e^{Õ(log³ n)} | proved |  | `TNLean.MPS.AreaLaw.ALVV.exists_efficient_low_density_agsp` |
| 1429 | (LD): bounded operator H̃_M with energy within 1/2 | false, corrected | same centring | `TNLean.MPS.AreaLaw.ALVV.exists_efficient_low_density_agsp` |
| 1431 | (LD): time e^{Õ(log³ n)} | missing | declared cost |  |
| 1447 | n^{O(k)} = e^{Õ(log² n)} | imprecise | k = ℓ² is of order log² n, so the exponent is log³ n, as in the theorem |  |
| 1457 | the terms may be replaced by the projections on their ranges | proved |  | `TNLean.MPS.AreaLaw.isGapped_hamiltonian_supportProj` |
| 1508 | detectability lemma | proved | products over a sequence, any labelling | `ContinuousLinearMap.norm_sq_complementProd_le` |
| 1528 | its converse | proved | with 3 in place of 4 | `TNLean.MPS.AreaLaw.one_sub_three_mul_le_norm_sq_physicalDetectability` |
| 1546 | H̃ is frustration free with the ground space of H | proved |  | `TNLean.MPS.AreaLaw.ALVV.threeRegion_apply_eq_zero_iff` |
| 1548 | Schmidt rank ≤ d²+2 at every cut | false, corrected | d²+3 at the boundary of a region (`alvv16_ff_rank`, `alvv16_frustration_free_truncation_rank`) | `TNLean.MPS.AreaLaw.exists_physicalFrustrationFreeTruncation_rank_gt_sq_add_two` |
| 1550 | gap Ω(γ) | proved | γ/(3(γ+4)) | `TNLean.MPS.AreaLaw.physicalFrustrationFreeTruncation_gap` |
| 1583 | (FF): D, Δ, viability and bond of the A_i | proved | without uniqueness of the ground state; here γ ≤ 1 for d ≥ 2 | `TNLean.MPS.AreaLaw.ALVV.exists_frustrationFree_improving_family` |
| 1587 | (FF): time n^{1+o(1)} | missing | declared cost |  |
| 1598 | H̃ has norm O(1) | false, corrected | O(ℓ) (`alvv16_ff_truncated_norm`) |  |

## Algorithms [1612–1881]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 1618 | without a bound on the gap, iterate over values and keep the lowest states | missing | needs a comparison of the runs by energy |  |
| 1779 | Theorem t:alg1 (DG): output, probability 1−1/n | proved | for every n ≥ 2 and d ≥ 2; an upper bound of r and the number of states are inputs | `TNLean.MPS.AreaLaw.ALVV.exists_dgAlgorithmProgram_success_poly_cost` |
| 1779 | its running time n^{Õ(γ⁻²)} | narrower | cost model | `TNLean.MPS.AreaLaw.ALVV.exists_dgAlgorithmProgram_success_poly_cost` |
| 1779 | probability 1−1/poly(n) (footnote) | proved | probability above 1−1/n^m for every m ≥ 1; the bound of the degree of the cost does not depend on m | `TNLean.MPS.AreaLaw.ALVV.exists_dgAlgorithmProgram_success_poly_cost` |
| 1786 | the sets stay .015-viable of dimension ≤ Ds² | proved |  | `TNLean.MPS.AreaLaw.exists_physical_dg_canonical_sampleOnce_printed_node_tree_failure_le` |
| 1788 | the energy estimates stay within a constant ≤ 10 | proved | errors in (−1/2, 9/2); the source has ±3 | `TNLean.MPS.AreaLaw.ALVV.IsMergeTreeEnergyEstimate.energy_bounds` |
| 1813 | gain of one step of the final filter | false, corrected | `alvv16_final_filter_gain` | `TNLean.MPS.AreaLaw.exists_twoQubit_counterexample_printedFilterGain` |
| 1814 | the printed number of steps gives δ-viability | proved |  | `TNLean.MPS.AreaLaw.exists_physical_dg_sampleOnce_printed_step_closeness` |
| 1815 | energy ≤ ε₀+δγ and mutual δ-closeness | proved | for δ min(1,γ) in the theorem | `TNLean.MPS.AreaLaw.ALVV.exists_dgAlgorithmProgram_success_poly_cost` |
| 1829 | Theorem t:unique (FF): overlap ≥ 1−δ for δ = n^{−ω(1)} | narrower | 1/δ polynomial in n | `TNLean.MPS.AreaLaw.ALVV.exists_ffAlgorithmProgram_success_poly_cost` |
| 1829 | its running time n^{1+o(1)}M(n) | narrower | cost model; cost (n+2)^{6p+18} for 1/δ ≤ C(n+1)^p | `TNLean.MPS.AreaLaw.ALVV.exists_ffAlgorithmProgram_success_poly_cost` |
| 1839 | r and s are constant | imprecise | s grows like log n at failure probability 1/n |  |
| 1841 | ξ = n^{−(1/2+ω(1))} with quasi-linear bonds | imprecise | ranks ≤ s/ξ² are then superpolynomial; o(1) must be meant, here and in δ |  |
| 1853 | the number of iterations is logarithmic | imprecise | the final loop has τ = 10‖H‖γ⁻¹log(1/δ) steps, of order n when ‖H‖ is; the proof does not count them |  |
| 1863 | a viable set for T is viable for T′ ⊆ T, and an operator with cutoffs η−μ, η improves it for T′ | proved |  | `Submodule.IsViable.of_target_le`, `Submodule.IsViable.spectralProjector_between_cutoffs` |
| 1869 | Theorem t:alg2 (LD): r orthonormal states of energy ≤ ε₀+η−μ+δ | false, corrected | false for r = dim H_{[ε₀,ε₀+η]}; proved for dim H_{[ε₀,ε₀+η−μ]} (`alvv16_low_energy_family_scope`) | `TNLean.MPS.AreaLaw.ALVV.exists_ldAlgorithmProgram_success_quasipoly_cost`, `TNLean.MPS.AreaLaw.ALVV.exists_chain_no_orthonormal_full_window_energy_le` |
| 1869 | its running time 2^{polylog n} | narrower | cost model | `TNLean.MPS.AreaLaw.ALVV.exists_ldAlgorithmProgram_success_quasipoly_cost`, `TNLean.MPS.AreaLaw.ALVV.exists_marginScale_exponent_le_log_pow` |
| 1880 | the states need not be low-energy eigenstates | proved | for the Ritz vectors of a space δ-close to the target, not for the last space of an actual run | `TNLean.MPS.AreaLaw.ALVV.exists_isCloseTo_ritz_not_eigenvector` |

## Discussion [1883–1902]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 1891 | trade-off 2^{log^{3/2−μ}D}Δ < 1 for every μ > 0 | proved | for the parameters of `c:goodagsphardtrunc` at large width | `TNLean.MPS.AreaLaw.eventually_two_rpow_log_rpow_mul_contraction_lt_one` |
| 1892 | D ≈ exp(log³ d/γ) | narrower | gap | `TNLean.MPS.AreaLaw.ALVV.exists_efficient_gapped_agsp` |
| 1893 | soft truncation gives polynomial bond at all cuts | proved |  | `TNLean.MPS.AreaLaw.ALVV.exists_efficient_gapped_agsp` |

## Appendix [1918–2118]

| Lines | Assertion | Verdict | Remark | Declaration |
|---|---|---|---|---|
| 1932 | inclusion–exclusion for e^{−βH} − M_r(H) | proved |  | `ClusterExpansion.exp_sub_truncatedExp` |
| 1944 | factorization of ρ_I | proved | as the sum over words containing I and avoiding its boundary | `ClusterExpansion.hasSum_words_clusterPart` |
| 1948 | ‖e^{−βH_Ī}‖ ≤ 1 | false, corrected | the terms need not be nonnegative; the cause of the failure of [1284] |  |
| 1992 | the sum over the words with given components factorizes | proved |  | `ClusterExpansion.clusterOp_biUnion` |
| 2004 | M_r(H) as a sum over segments | proved |  | `ClusterExpansion.truncatedExp_eq_sum_noncommProd_clusters` |
| 2011 | the MPO tensor and its bond | proved |  | `TNLean.MPS.AreaLaw.trace_explicitClusterMPOTensorOnStates_eq`, `TNLean.MPS.AreaLaw.card_clusterSignalState_le` |
