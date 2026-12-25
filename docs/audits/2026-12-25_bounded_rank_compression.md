# Compression of matrix spaces of rank at most two and three

A space `S` of linear maps of rank at most `r` without a common kernel vector, on a space of
dimension at least `r + 2`, sends a subspace of codimension `r - 1` into a line in each of the
following cases.

- `S` has an element of rank `r`, and `dim M (ker X) ≤ 1` for all `M` in `S` and all `X` in `S` of
  rank `r` (`Matrix.exists_line_of_finrank_map_ker_le_one`).
- Two elements of `S`, one of them of rank `r`, have ranges spanning a space of dimension at least
  `2 r - 1` (`Matrix.exists_line_of_le_finrank_range_sup`).

Both use the inequality `dim M (ker X) + dim (im X + im M) ≤ 2 r` for `X` of rank `r`
(`Matrix.finrank_map_ker_add_finrank_sup_le`).

The compression theorems `Matrix.rank_le_two_compressed_pred_one_rect` and
`Matrix.rank_le_three_compressed_rect` keep their statements and follow from these results, the
second one with transposition. They were previously proved by a diagonal normal form, minors, and a
case distinction on matrix entries. Only private lemmas were removed.

## The case of one last row in the `4 × n` classification

In the classification of spaces of `4 × n` matrices of rank at most three with `n ≥ 5`
(`Matrix.rank_le_three_four_by_ge_five_classification`, statement unchanged), the case where the last
rows are multiples of one vector now follows from `Matrix.exists_compressed_of_hyperplane`: the space
maps the hyperplane annihilated by that row into the first three coordinates. That theorem rests on
`Matrix.exists_range_le_or_line_of_finrank_range_le_two`, the statement for rank at most two in the
form used there.

| Removed | Replacement |
|---------|-------------|
| `Matrix.rank_le_three_four_by_ge_five_dim_v_one`, `Matrix.rank_le_three_four_by_ge_five_dim_v_one_of_u02_zero` | `Matrix.exists_compressed_of_hyperplane` |
| `Matrix.finrank_range_le_one_of_two_minor` | none; it was used only in the removed proofs |
| `Matrix.exists_unit_fin_three_fix_zero_col1` | none; it was used only in the removed proofs |

`Submodule.exists_le_le_finrank_eq` (a subspace of each intermediate dimension between two given
subspaces) moved from a private lemma of `QuquartRootRank` to `MultiThreeBlockRootRank`.

The cases where the last rows span a space of dimension two or three are unchanged: there the
transposed space acts on a space of dimension four, below the bound `r + 2 = 5`, and row-bordered
skew-symmetric spaces occur.
