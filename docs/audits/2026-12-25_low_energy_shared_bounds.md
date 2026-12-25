# Shared bounds in the low-energy algorithm

Several proofs for the low-energy algorithm of arXiv:1602.08828v2 repeated the same argument with
different constants. Each such argument is now stated once and cited.

- `Real.log_mul_sq_le_of_le_log_scale` (`LowEnergyAlgorithm/LogScale.lean`). If
  `0 < e ≤ K (1 + w) v^k / g`, where `v = 1 + log m + log (1 / g) + log (1 + w)`, then
  `log (m e²) ≤ (2 k + 2 + 2 log K) v`. The independent-scale window has `k = 6` and
  `K = C + 1`; the additive-bandwidth window has `k = 2` and `K = A + 2`. Both had their own
  proof.
- `Entropy.exists_compression_min_between_of_place_energy` and
  `Entropy.isCloseTo_comap_regionTensorCoordinates_of_isViable` (`Algebra/RegionTensorCoordinates.lean`).
  An energy bound for an operator placed on a region gives bounds on the least eigenvalue of its
  compression to a regional subspace. A regional subspace that is viable for the ground space
  gives a subspace of the chain close to it. Three energy estimates wrote out this transport in
  the tensor coordinates of the region.
- `trimRadius_budget_le` and `isOpenMPS_of_mem_nativeFullIntervalSpace_of_rankBound`
  (`LowDensity/AffineFilterTrimConvergence.lean`). The trimming radius `ζ / (D √(L + 1))`
  keeps the per-step leakage within `2 ζ`. A rank-bounded full-interval span consists of open
  matrix product states of bond `count ⌈count / ξ²⌉`. Both the low-density and the
  degenerate-ground filter-and-trim refinements proved both steps; the second lemma was private
  to the degenerate-ground file and the private `sqrt_trim_count_le` went into the first.
- The Ritz energy step of the degenerate-ground refinement cites the QICLean scalar-shift
  identity `Matrix.re_inner_toEuclideanCLM_sub_real_smul_one` instead of reproving it.

The hypothesis `2 ≤ D` of `exists_native_soft_word_compressed_energy_estimate_of_precision` and
`exists_soft_word_node_energy_update_of_precision` follows from `50 ℓ² ≤ D` and `21 ≤ ℓ`. It is
removed from both.

| Removed | Replacement |
|---------|-------------|
| `Real.interleaved_log_polynomial_base_le` | `Real.log_mul_sq_le_of_le_log_scale` with `k = 6`, `K = C + 1` |
| `Real.one_le_interleaved_log_scale` | `Real.one_le_log_scale`, which needs only `1 ≤ m` and `0 ≤ w` |

Two other hypotheses are never used: `δ < 1` in
`exists_affine_filter_trim_root_refinement_orthonormal_ritz_output` and in
`exists_dg_affine_filter_trim_ritz_output`. Their callers are in `QueryProgram/`, which is
being changed elsewhere, so they are left for a later change.
