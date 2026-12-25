# Lemmas that QICLean or Mathlib states

QICLean#1668 states each matrix, channel and entropy lemma once. While moving the pin to it, five
public declarations of TNLean turned out to be copies of statements of QICLean or Mathlib. They are
removed, and their uses call the replacement.

| Removed declaration | Replacement |
|---------------------|-------------|
| `MPSPreparation.l2_opNorm_single_one_rect_le` | `Matrix.l2_opNorm_single_one` (QICLean), an equality |
| `MPSPreparation.norm_entry_le_l2_opNorm_rect` | `Matrix.norm_apply_le_l2_opNorm` (Mathlib) |
| `MPSPreparation.l2_opNorm_le_sum_norm_entry_one` | `Matrix.l2_opNorm_le_sum_norm_entry` (QICLean) |
| `MPSTensor.MPOSymmetry.klein_cases` | `Multiplicative.zmod2sq_cases` (QICLean) |
| `MPSTensor.MPOSymmetry.toEuclideanLin_mul_rect` | `Matrix.toLpLin_mul_same` (Mathlib) |

The nonnegativity hypotheses of `residual_coordinateSliceOperator_le`,
`centeredNorm_coordinateSliceOperator_le` and `centeredNorm_coordinateSliceOperator_le_two_mul`, and
the instance arguments that `ringEquiv_single_one_eq` and `dim_preserved` do not use, are dropped.
