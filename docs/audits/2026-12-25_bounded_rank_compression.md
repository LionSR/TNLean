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

The classification of spaces of `4 × n` matrices of rank at most three with `n ≥ 5` is not covered:
the transposed space acts on a space of dimension four, which is less than `r + 2 = 5`, and
row-bordered skew-symmetric spaces occur as a further case.
