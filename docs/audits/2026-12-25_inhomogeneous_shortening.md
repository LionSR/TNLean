# Long proofs in `MPS/Preparation/Inhomogeneous`

An audit of the 27 proofs of at least 70 lines in `TNLean/MPS/Preparation/Inhomogeneous/`. No
statement changes.

## Shortened

| Proof | Change |
|---|---|
| `le_norm_chainState_sq_of_choi_domination` | the completely positive residual is QICLean `Matrix.isCPMap_sub_smul_tracePrepareMap_of_choi_domination` |
| `exists_isPreparedInDepth_inhomogeneous_le_log_eventually_of_window_domination`, `exists_isPreparedInDepth_le_log_eventually_of_rectangular_window_domination`, `exists_isInhomogeneousLongRangeSectorMixing_of_windowClass`, `exists_isPreparedInDepth_inhomogeneous_le_log_of_choi_domination` | halving the Choi minorization strength is the new `Matrix.smul_kronecker_one_le_of_le` (`InhomogeneousDoeblin`), stated once instead of four times |
| `exists_isPreparedInDepth_inhomogeneous_le_log_eventually_of_window_domination` | `η ≤ 1` is QICLean `Matrix.le_one_of_choi_domination` |
| `exists_rectangular_block_mixing_of_window_domination`, the window-domination preparation above, `exists_isCoherentPairApproximable_of_isInhomogeneousLongRangeSectorMixing` | the bound `blockOffset ℓ k + ℓ k ≤ N` is the new `blockOffset_add_le` (`MPS/Transfer/RenormalizationFixedPoint/BlockSites.lean`) |
| `exists_isPreparedInDepth_normalizedChainState`, `exists_inhomogeneousLongRange_depth_le_log_log_of_uniform_rate_varying_labels` | the one-block pair is the new `exists_pairFamilyVector_eq_normalized_chainPosState` (`InhomogeneousSequence`), instead of two verbatim copies |
| `exists_isOneRoundConversion_inhomogeneousLongRange_sequence` | unit norms, nonvanishing and the self-error come from `norm_smul_inv_norm`, `coe_ne_zero_of_norm_eq_one` and `one_sub_norm_inner_self_le` |
| `norm_mixedMapLM_interval_le_of_window_contraction` | the composition norm bound applies to the product directly; the restated compositions are gone |
| `isInhomogeneousLongRangeWindowClass_skewedGHZChainTensor` | the one-site evaluation is stated once |
| `exists_product_isometricExtension_of_bondDim_one` | a scalar idempotent is `0` or `1` (`IsIdempotentElem.eq_zero_or_one`) |
| `abs_norm_chainState_sq_sub_sum_weight_le`, `norm_polarPos_inhomogeneousBlockSum_sub_le` | dimension products by `gcongr`; products of moduli at most one by Mathlib `Finset.prod_le_one₀` |
| `exists_isCoherentPairApproximable_of_isInhomogeneousLongRangeSectorMixing`, `exists_isPreparedInDepth_le_log_eventually_of_corner_reference_mixing` | the square root of `K e^{-rq}` via `Real.exp_half`; otherwise these are single linear arguments |

## Removed

| Removed | Replacement |
|---|---|
| `MPSPreparation.prod_le_one_of_mem` (`InhomogeneousLongRangeSectorSum`) | Mathlib `Finset.prod_le_one₀`, the same statement |

## Read and not shortened

Each was read in full. No shorter argument was found.

- `exists_isMeasurementConversion_inhomogeneousLongRange_tree`: a chain of distinct constructions,
  with no repeated block.
- `exists_norm_sector_overlap_sub_weight_le`: each step feeds a different hypothesis of the
  telescoping estimate. Only its product bound changed (to `Finset.prod_le_one₀`).
- `sum_star_prod_mul_prod`: an index induction, already split into its step and tail.
- `exists_inhomogeneous_tendsto_zero_not_log_depth`, `isPairApproximable_skewedGHZChain`,
  `skewedGHZChain_infidelity_lower_bound`: explicit numerical witnesses with distinct steps.
- `exists_inhomogeneousLongRange_of_two_clog`: a three-way case split whose cases differ.
- `exists_uniform_reference_bounds`: the linear map must be built with its additivity and
  homogeneity; no bundled version exists.
- `exists_isPreparedInDepth_inhomogeneous_sequence_le_log_of_two_clog`: resembles the one-round
  sequence proof, but its depth conclusion holds at every length, not eventually, so a shared
  lemma would not pay.
- `exists_merged_chain`: only a short orthonormality case split could be compressed.
- `exists_norm_transferMatrix_zeroPad_sub_cornerReferenceMap_le`: reindexing would save a few
  lines at the cost of a less direct sum.

## Second pass: ordered products as rectangular intervals

The bridge `MPSChainTensor.transferMap_interval_eq_channelInterval`
(`MPS/Tensor/Chain/Interval.lean`) identifies the transfer map of a chain interval with QICLean's `Matrix.channelInterval` of the site maps. Two supporting
lemmas come with it: `Matrix.channelInterval_congr`, which says an interval depends only on its
own sites, and `VaryingBondChain.channelInterval_siteTransferAt_ofChain`
(`MPS/Tensor/VaryingBond/RectangularIntervals.lean`). With them:

| Proof | Change |
|---|---|
| `exists_compatible_density_family` | QICLean `Matrix.exists_compatible_channelInterval_densities`, instead of its own fixed-point and list-product argument |
| `norm_gram_block_sub_transport_le_of_window_domination` | QICLean `Matrix.exists_channelInterval_residual_of_window_domination` supplies the residual, instead of its own partition into windows |
| `norm_gram_block_sub_transport_le_of_choi_domination` | its Gram estimate is now the new `norm_gram_sub_transport_le_of_residual` (`InhomogeneousDoeblin`), shared with the window version |
| `exists_isPreparedInDepth_inhomogeneous_le_log_eventually_of_window_domination` | the special case `ofChain` of `exists_isPreparedInDepth_le_log_eventually_of_rectangular_window_domination` |

## Not a special case: the gapped filter-and-trim output

`exists_dg_affine_filter_trim_ritz_output` (`DegenerateGround/DGAffineFilterRefinement.lean`) is
not a special case of `exists_affine_filter_trim_root_refinement_orthonormal_ritz_output`
(`LowDensity/LDFilterTrimRefinement.lean`), for three reasons:

1. Its statement fixes the gapped parameters (`dgStep3TargetCloseness` and the
   `dgAffineRefinement*` bonds and radius), not the low-density ones.
2. Its filter is scaled to the gap `γ`. The low-density theorem with `etaLD = γ` would need a
   bound on `dim G(γ)`, and `G(γ)` also contains the eigenvectors at `μ + γ`. A bound on the
   ground dimension does not supply that.
3. It also concludes that the Ritz span and the ground space are mutually `δ/2`-close. The
   low-density theorem bounds only the energies.

The two proofs share about 20 lines: the reference, the per-step budget, the convergence of the
iterate and its bond. Extracting them saves only 5 to 10 lines net, so they stay as they are.
`exists_uniform_bandwidth_raw_chebyshev_root_refinement_orthonormal_ritz_output` uses a different
filter and iteration and shares only the parameter positivity and the low-density basis.
