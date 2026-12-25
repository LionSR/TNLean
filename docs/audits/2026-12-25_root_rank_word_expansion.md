# Word expansion without a classification of singular matrix spaces

The root-rank bounds for arXiv:1708.00029, Theorem 4.1, in bond dimension at most four rested on
the list of all spaces of singular `4 × 4` matrices, with a separate proof of word expansion for
each class. They now rest on one criterion: a matrix space `S` with `dim U ≤ dim (S U)` for every
subspace `U` of `ℂ^d` is word-expanding (`Matrix.hasWordExpansion_of_nondecreasing`). An
irreducible space either satisfies it or sends a subspace of dimension `a < d` into one of
dimension `b`, `1 ≤ b < a` (`Matrix.nondecreasing_or_exists_compression`). For `d = 4` the pairs
`(a, b)` are `(2, 1)`, `(3, 1)` and `(3, 2)`. The first two were already treated, and the last is
the transpose of the first.

No theorem about channels or tensors changed its statement. The modules `QuarticKoszulExpansion`
and `QuarticSkewExpansion` are deleted.

| Removed | Replacement |
|---------|-------------|
| `Matrix.hasWordExpansion_of_isKoszulSubspace`, `Matrix.hasWordExpansion_of_isRowBorderedSkewThree` | `Matrix.hasWordExpansion_of_irreducible_fin_four`, which has the same conclusion for every irreducible subspace of `M_4(ℂ)` |
| `Matrix.koszul_rigidity_fin_four`, `Matrix.exists_isUnit_mem_sq_of_isKoszulSubspace`, `Matrix.rowSpace_expansion_fin_four`, `Matrix.finrank_le_mul_add_mul_of_borderedSkew_std`, `Matrix.exists_isUnit_mem_sq_of_borderedSkew_std` | none; they were steps of the two proofs above |
| `Matrix.finrank_le_mul_of_isKoszulSubspace`, `Matrix.finrank_le_mul_of_le_equiv_skew_of_rank_pred` | `Matrix.finrank_le_mul_of_nondecreasing`, for spaces that decrease no dimension |
| `Matrix.mul_self_eq_top_of_equiv_skew` | none; it was a step of `Matrix.hasWordExpansion_of_equiv_skew`, which has a new proof |
| `Matrix.allSingular_rank_le_one_fin_four`, `Matrix.exists_submatrix_three_det_ne_zero_of_rank_three` | none; used only by the deleted modules |

`Matrix.allSingular_classification_fin_four` and the modules proving it are kept, although no
other theorem uses them now. The same holds for `Matrix.allSingular_classification_fin_three`:
no other theorem uses it, in bond dimension five or elsewhere. Both are complete classifications
of the spaces of singular `3 × 3` and `4 × 4` matrices and stay as results in their own right.

## One theorem for every bond dimension at most four

The case analysis of `Matrix.hasWordExpansion_of_irreducible_fin_four` works verbatim for every
`d ≤ 4`. If `b = 1`, then `a ≥ 2 ≥ d - 2` and `Matrix.hasWordExpansion_of_compressed_line`
applies. Otherwise `(a, b) = (3, 2)` with `d = 4`, whose transpose is `(2, 1)`. For `d ≤ 1`
the space has dimension at most one. It is now the proof of
`Matrix.hasWordExpansion_of_irreducible_le_four`, which moves to `QutritRootRank`. The module
`QuarticCompressedExpansion` is deleted.

| Removed | Replacement |
|---------|-------------|
| `Matrix.hasWordExpansion_of_irreducible_fin_four` | `Matrix.hasWordExpansion_of_irreducible_le_four` at `d = 4` |
| `Matrix.hasWordExpansion_of_irreducible_le_three` | `Matrix.hasWordExpansion_of_irreducible_le_four` |

Beyond `d = 4` the argument stops. At `d = 5` the pairs `(2, 1)`, `(3, 2)` and `(4, 3)` are
open, and from `d = 6` on there are irreducible spaces that are not word-expanding; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
