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

## Declarations that serve only the two classifications

The declarations below are used only in the proofs of
`Matrix.allSingular_classification_fin_three` and `Matrix.allSingular_classification_fin_four`.
Nothing else in the library uses them. An asterisk marks a private declaration.

- `QuarticAllSingular`, all 6: `Mat4`*, `Vec4`*, `Vec3`*,
  `allSingular_rank_three_dim_v_eq_three_fin_four`,
  `allSingular_rank_le_two_of_no_rank_three_fin_four`, `allSingular_classification_fin_four`.
- `QuarticAllSingularBalanced`, all 21: `Mat4`*, `Vec4`*, `Mat3`*, `Vec3`*,
  `isUnit_transpose_four`*, `map_mul_left_right_transpose`*,
  `isRowBorderedSkewThree_transpose_of_mul_left_right`,
  `isKoszulSubspace_transpose_of_mul_left_right`, `swap_mul_shear`*, `isUnit_swap`*,
  `isUnit_shear`*, `isRowBorderedSkewThree_of_forall_eq`*, `balanced_finish`*,
  `notMem_map_of_forall_dotProduct_eq_zero`*, `borderShear_mul`*, `balanced_normalized`*,
  `mul_blockDiag31One_apply_three`*, `blockDiag31One_mul_apply_three`*,
  `blockDiag31One_conj_col`*, `blockDiag31One_conj_row`*,
  `allSingular_rank_three_dim_u_v_eq_two_fin_four`.
- `QuarticAllSingularLowRank`, 14 of 21: `Vec4`*, `eq_zero_or_eq_zero_of_quad_mul_quad`,
  `mul_three_lin_force_third`, `isUnit_of_isCompl_cols`*,
  `exists_units_mul_eq_diag_of_rank_fin_four`*, `exists_units_mul_eq_diag1110`, `blockDiag31One`,
  `blockDiag31One_castSucc_castSucc`*, `blockDiag31One_castSucc_last`*,
  `blockDiag31One_last_castSucc`*, `blockDiag31One_last_last`*, `blockDiag31One_mul`,
  `blockDiag31One_one`, `blockDiag31One_conj_diag1110`.
- `QuarticAllSingularSmallU`, 18 of 25: `Mat3`*, `Vec3`*, `compressed_two_one_of_mul_left_right`,
  `compressed_two_one_transpose_of_mul_left_right`, `exists_unit_col0_fin_three`*,
  `mul_apply_four`*, `entries_of_mul_eq_one`*, `isUnit_midBlock`*, `midBlock_mul_apply`*,
  `mul_midBlock_apply`*, `signedCycle_mul_apply`*, `mul_shearedCycle_apply`*,
  `isRowBorderedSkewThree_of_forall`*, `comp21_of_zero_cols03`*,
  `allSingular_dim_u_eq_one_v_eq_one`*, `allSingular_dim_u_eq_one_v_eq_two`*,
  `allSingular_rank_three_dim_u_eq_one_fin_four`, `allSingular_rank_three_dim_v_eq_one_fin_four`.
- `QuarticAllSingularSurjective`, all 20: `Mat4`*, `Vec4`*, `Mat3`*, `Vec3`*, `vec4_ext`*,
  `diagonal_apply_three`*, `P1_mul`*, `mul_P1_Q1`*, `eta_skew_three`*,
  `exists_congruence_skew_three`, `normalized_extract`*, `normalized_skew_branch`*,
  `normalized_koszul_branch`*, `allSingular_rank_three_dim_u_eq_three_normalized_fin_four`,
  `mul_blockDiag31One_apply_three`*, `blockDiag31One_mul_apply_three`*,
  `blockDiag31One_conj_col`*, `blockDiag31One_conj_row`*, `skewNormal_mulVec`*,
  `allSingular_rank_three_dim_u_eq_three_fin_four`.
- `QutritRootRank`, 19 of 23: `QutritVec`*, `AllSingularCase`*, `lrMap`*, `ent`*, `uMap`*,
  `vMap`*, `single_ne_zero`*, `eq_zero_of_two_mul`*, `mulVecLin_inj_of_left_inv`*,
  `finrank_pos_of_ne_bot`*, `span_eq_of_finrank_one`*, `allSingular_rank_le_one`*,
  `allSingular_pullback`*, `coeff_eq_zero_of_cubic`*, `eta_skew_three`*, `transpose_skew_three`*,
  `mul_combination_eq_skew`*, `allSingular_with_diag110`*, `allSingular_classification_fin_three`.
- `RectRankTwoCompression`, 2 of 17: `rank_le_one_dichotomy_rect`,
  `exists_units_mul_eq_diag11_rect`.
