# Word expansion of spaces sending a large subspace into a line

Let `S ⊆ M_d(ℂ)` be irreducible and send a subspace `U` with `2 ≤ dim U < d ≤ dim U + 2` into a
line. Then `S` is word-expanding (`Matrix.hasWordExpansion_of_compressed_line`): for `K ⊆ S` and
`n ≥ 1` a dimension count gives `dim K ≤ dim (Sⁿ K + K Sⁿ)`. No normal form is used, and no
invertible matrix in a power of `S` has to be found.

The irreducible subspaces of `M_4(ℂ)` that decrease some dimension are covered by this theorem and
transposition. Their word expansion previously used a normal form with several branches, an
invertible matrix in `S²` or `S³` for each branch, and a separate treatment of `(d - 1, 1)`. No
theorem about channels or tensors changed its statement.
`Matrix.hasWordExpansion_of_compressed_pred_one` keeps its statement and is now a special case.

The modules `QuarticCompressedAhat` and `QuarticCompressedNormForm` are deleted.

| Removed | Replacement |
|---------|-------------|
| `Matrix.hasWordExpansion_of_compressed_two_one_fin_four`, `Matrix.hasWordExpansion_of_compressed_sq_one_std` | `Matrix.hasWordExpansion_of_compressed_line`; it does not need an element of rank three |
| `Matrix.finrank_le_wordExpand_three_of_compressed_sq_one_std`, `Matrix.finrank_le_finrank_mul_add_mul_of_compressed_pred_one` | `Matrix.hasWordExpansion_of_compressed_line` at the powers three and two |
| `Matrix.rank_three_iff_of_compressed_two_one_std`, `Matrix.exists_isUnit_mem_sq_of_compressed_dim_ahat_ge_two_std`, `Matrix.exists_isUnit_mem_sq_of_compressed_cf_fg_two_std`, `Matrix.exists_isUnit_mem_cube_of_compressed_sq_one_std`, `Matrix.exists_isUnit_mem_sq_of_rank_three_mul` | none; they were steps of the deleted proofs |
| `Matrix.exists_units_mul_eq_diag1100` | `Matrix.exists_units_mul_eq_diag11_rect` |
| `Matrix.finrank_range_ge_three_of_submatrix_det_ne_zero` | none; its contrapositive is `Matrix.submatrix_three_det_eq_zero_of_rank_le_two_rect` |

The theorem also covers the `(3, 1)`-compressed subspaces of `M_5(ℂ)` and, by transposition, the
`(4, 2)`-compressed ones. The modules treating those by normal forms (`CodimTwo*`, `QuinticDimTwo*`
and most of `QuinticCompressedExpansion`) are removed in
`2026-12-25_dimension_five_compressed_normal_forms.md`.

## The invertible square of a `(d - 1, 1)`-compressed space

`Matrix.exists_isUnit_mem_sq_of_compressed_pred_one` said that an irreducible
`(d - 1, 1)`-compressed subspace of `M_d(ℂ)`, `d ≥ 3`, has an invertible matrix in its square. It
was the step of the earlier proof of `Matrix.hasWordExpansion_of_compressed_pred_one`, and nothing
has used it since that theorem became a special case of
`Matrix.hasWordExpansion_of_compressed_line`. It is removed with its two private steps
(`compressed_std_exists_isUnit_mem_sq`, `compressed_similarity_std`) and its blueprint lemma.

| Removed | Replacement |
|---------|-------------|
| `Matrix.exists_isUnit_mem_sq_of_compressed_pred_one` | none needed; the word-expansion conclusion it served is `Matrix.hasWordExpansion_of_compressed_pred_one` |
