# The balanced gauge, condition C1, and long proofs read again

## Gauges and positive definite eigenvectors

Four proofs repeated the same steps: a gauge carries a positive eigenvector of one transfer map to
one of the other, irreducibility makes it a multiple of the known one, and the gauge is therefore
a multiple of a unitary matrix. `Transfer/Irreducible/UnitaryGauge.lean` states them once.

* `mapLM_mul_mul_conjTranspose_eq_smul`: `B_i S = ζ S A_i` and `E_A(τ) = a τ` give
  `E_B(S τ S†) = |ζ|² a S τ S†`.
* `eq_and_exists_pos_smul_of_posDef_eigenvectors`: positive definite eigenvectors of an irreducible
  positive map have the same eigenvalue and are positive multiples of each other.
* `exists_eq_smul_unitary_of_mul_conjTranspose_eq_smul_one`: `X X† = q 1` gives `X = c U`.
* `exists_unitaryConj_of_gaugePhase_data_of_irreducible`: the gauge between tensors with row sums
  `a 1` and `b 1` is a multiple of a unitary matrix, and `|ζ|² a = b`. The unital statement is the
  case `a = b = 1`.

`IsBalanced.exists_unitary_gauge` uses them for the transfer map and for its adjoint. The remaining
step, that `P σ P = k σ` with `P, σ > 0` makes `P` scalar, follows from uniqueness of the positive
square root: `σ^{1/2} P σ^{1/2}` and `k^{1/2} σ` have the same square.

## Uniqueness in PGVWC07 without rescaling

The intertwiner between two tensors with the same state at one length was proved for a tensor with
`∑ B_i B_i† = 1`, so the proofs for other weights rescaled both tensors first. The normalization
served only to pass condition C1 to longer lengths, for which one nonzero letter is enough.

| Statement | Before | Now |
|---|---|---|
| `exists_intertwiner_of_fixedLength_mpv_eq` | `∑ B_i B_i† = 1` | some `B_i ≠ 0` |
| `exists_unitaryConj_of_intertwines_of_isNBlkInjective` | row sums `1`, `1`; `\|x\| = 1` | row sums `b 1`, `c 1`; `\|x\|² c = b` |
| `exists_intertwiner_of_physicalCutWindow` | canonical form | some `A_i ≠ 0` |
| `exists_isNBlkInjective_le_of_canonical`, now `exists_isNBlkInjective_le` | canonical form | condition C1 and `D ≥ 2` only |

`pgvwc07_uniqueness_of_weighted`, `pgvwc07_uniqueness_of_canonical_form`,
`pgvwc07_uniqueness_of_nondegenerate` and `QuadraticReconstructionSolution.exists_unitary_phase`
keep their statements and no longer rescale. `isNBlkInjective_of_fixedLength_mpv_eq` states that
condition C1 passes to every tensor with the same nonzero state.

| Removed | Replacement |
|---|---|
| `isNBlkInjective_of_le_of_canonical` | `isNBlkInjective_of_le_of_apply_ne_zero` |
| `cutRank_mpv_eq_of_canonical` | `cutRank_mpv_eq_of_isNBlkInjective_of_le` |
| `exists_isNBlkInjective_le_of_canonical` | `exists_isNBlkInjective_le` |
| `sum_inv_smul_mul_conjTranspose_eq_one` | none; it was the rescaling step |
| last conclusion of `exists_unital_gauge_of_isNBlkInjective` (longer lengths) | `isNBlkInjective_of_le_of_apply_ne_zero` |

## Other proofs with a shorter argument

* `CanonicalFormData.r_eq_one_of_shifted_transfer_trace`: the fixed matrices of the blocks stay
  independent under the injective map from matrices to vectors, so their number is at most the
  dimension of the eigenspace.
* `CommutingForm.exists_positive_cyclic_eta_block_decomposition`: the ring identity for the
  conjugated pair operator is one application of
  `reindex_product_placeAlong_ringWindow_of_etaPair_decomposition`.
* `isIrreducibleForm_kraus_isometry`, `sameMPV_sum_smul_ofFn` and
  `pRefinementCanonicalization_pullback`: mixing the physical index commutes with a weighted direct sum letter by letter (`toTensorFromBlocks_sum_smul`,
  now in `Refinement/IsometryTensor.lean`), so no computation of coefficients is needed.

## Read without a shorter argument

* Periodic refinement, spaces of matrices whose powers have dimension four:
  `four_le_finrank_pow_of_irreducible`, `five_le_finrank_pow_of_irreducible`,
  `rank_le_three_four_by_ge_five_dim_v_two`, `rank_le_three_four_by_ge_five_dim_v_three_false`,
  `mk_skew_rect_of_mu_ne_zero`, `exists_colOp_four_by_ge_five`,
  `isRowBorderedSkewThreeRect_leftMult_of_pow_four`, `exists_skew_three_col_proj_of_pow_four`,
  `exists_rank_one_left_subspace_of_pow_four`, `finrank_map_mulLeft_eq_one_of_pow_four`.
  The skew-symmetric normal form is already a single definition, `IsRowBorderedSkewThreeRect`, and is
  produced once, in the classification of `4 × n` spaces of rank at most three. The other proofs
  use it or treat cases in which it does not occur, so there is no second derivation to merge.
* `IsPeriodic.adjoint_pow_fixed_eq_smul_stepOrbitProjection`, `exists_gauge_of_isBiorthogonal`,
  `exists_multiBlockCompression_remainder_eq_zero_of_isSemisimpleModule`,
  `isSemisimpleModule_wordModule_of_hasInvariantProjectorClosure`,
  `exists_intertwiner_of_kronecker_chain`, `exists_wordEval_eq_and_aug_eq_zero`.
