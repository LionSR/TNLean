# Normalization of the weights in the translation-invariant canonical form

Scope: `TNLean/MPS/CanonicalForm/NormalBlocks/WeightNormalization.lean` and
`NormalBlocks/TPGauge.lean`, for Theorem 4 of arXiv:quant-ph/0608197.

The theorem `exists_pgvwc07_normalized_exact_form_after_rescaling_allow_empty` was reached from
`exists_pgvwc07_unital_dualDiag_from_arbitrary` through a structure with the same fields and four
intermediate statements, two of which repeated the conclusion of the theorem in full. It is now
proved directly: if there is no block, the scale is one; otherwise the weights are divided by the
largest one with `exists_weight_normalization`, the lemma already used for bases of normal tensors.
Its statement is unchanged.

Removed, with no use outside this proof:

| Declaration | Replacement |
|---|---|
| `PGVWC07PositiveLengthWitness` | the conclusion of `exists_pgvwc07_unital_dualDiag_from_arbitrary` |
| `exists_pgvwc07_positiveLengthWitness` | `exists_pgvwc07_unital_dualDiag_from_arbitrary` |
| `PGVWC07PositiveLengthWitness.exists_weight_normalization` | `exists_weight_normalization` |
| `PGVWC07PositiveLengthWitness.block_count_pos_of_exists_ne_zero_mpv` | an empty direct sum has zero coefficients at positive lengths |
| `exists_pgvwc07_normalized_exact_form_after_rescaling_of_exists_ne_zero_mpv` | the theorem; the family is nonempty by the previous line |
| `exists_pgvwc07_normalized_exact_form_after_rescaling_or_forall_pos_mpv_eq_zero` | the theorem, by cases on the number of blocks |

`exists_weight_normalization` moves from `BNTPresentation/PreparedBlocksNormalized.lean` to
`MPS/Transfer/Scaling.lean`, next to the lemma on a common factor of the weights, so that both uses
import it from below.

The predicate `IsPGVWC07CanonicalForm` and the block data `PGVWC07CanonicalFormData` in
`CanonicalForm/TranslationInvariant.lean` are unaffected.
