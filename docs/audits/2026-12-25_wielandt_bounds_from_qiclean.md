# The Wielandt bounds for tensors are read off from QICLean

`MPS/Transfer/Primitivity/` proved Theorem 1 of arXiv:0909.5347 from the lemmas of the source, for
normal tensors. QICLean proves the same spans for normal families of matrices, by the same
arguments. TNLean now states only the three bounds on `iIndex`, and the general one follows from the
bound for an element with a nonzero eigenvalue applied to the blocked tensor. That bound holds for
singular and invertible elements alike, so the case distinction disappears.

The modules `Bounds`, `Normal`, `RectangularSpan` and `InvertibleWordSpan` had 793 lines; one module
`Bounds` remains.

## Removed declarations

All names are in the namespace `MPSTensor`.

| Removed | Replacement |
|---|---|
| `iIndex_le_sq_of_mem_wordSpan_one_of_noninvertible_eigenvector`, `iIndex_le_sq_of_noninvertible_eigenvector` | `iIndex_le_sq_of_mem_wordSpan_one_of_nonzero_eigenvalue`, without the hypothesis that the element is singular |
| `wordSpan_eq_top_of_isNormal_of_mem_wordSpan_one_of_noninvertible_eigenvector`, `wordSpan_eq_top_of_isNormal_of_noninvertible_eigenvector` | `Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue` |
| `wordSpan_eq_top_of_isNormal_of_mem_wordSpan_one_of_isUnit` | `Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit` |
| `iIndex_le_of_isNormal_of_isUnit` | `iIndex_le_of_mem_wordSpan_one_of_isUnit` with `Kraus.apply_mem_wordSpan_one` |
| `exists_nonzero_trace_word_of_isNormal_sharp_pos` | `Kraus.exists_nonzero_trace_word_sharp_pos` |
| `vecMulVec_eigenvector_exact_wordSpan` | `Kraus.vecMulVec_eigenvector_mem_wordSpan_of_isNormal` |
| `cumulativeSpan_eq_top_of_isNormal` | `cumulativeSpan_eq_top_of_isNormal_sharp`, which also names the length |
| `eigenvector_spreading` | `Kraus.eigenvector_spreading_of_cumulativeSpan_eq_top`; the form of the source, for one exact length, is `Kraus.vectorSpreadSpan_eq_top_of_isNormal_of_eigenvector` |
| `isNormal_oneStepAugment_of_mem_wordSpan_one` | `Kraus.wordSpan_oneStepAugment_eq` |
| `krausRank_oneStepAugment` | `Kraus.wordSpan_oneStepAugment_eq` at length one |
| `wielandt_lemma2b` | none: its conclusion, that some length spans all matrices, is the definition of its hypothesis `Kraus.IsNormal` |
| `wielandt_blocked_assembly` | none: it served only `wielandt_lemma2b`; one length at which the words span all matrices follows from `Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue` for the blocked tensor and `Kraus.wordSpan_block` |
| `exists_hermitian_ne_zero_trace_zero_pow_fixedPoint` | `Kraus.exists_hermitian_ne_zero_trace_zero_pow_fixedPoint` |
| `transferMap_pow_fixed`, `exists_nonzero_evalWord_of_hasComplementaryFixedPointGap`, `transferMap_pow_ne_zero_of_hasComplementaryFixedPointGap` | none: unused, and immediate from \(\mathcal E^n(\rho)=\rho\ne0\) |

No hypothesis became stronger. The replacements hold for families indexed by an arbitrary type and
assume `Kraus.IsNormal` or, for the trace, one length at which the words span all matrices.

## Blueprint entries

The entries for one-step augmentation of a normal tensor, the first-letter form of case (3), the
blocked construction, the word of length at most \(D^2\) with nonzero trace and its eigenvector, the
nonvanishing of word products and of powers of the transfer map, and the Hermitian fixed point were
removed. Lemma 1 of the source, stated three times, is one entry. The nonzero-eigenvalue bound,
stated for singular elements in the Wielandt chapter and for all elements in the W-state chapter, is
one entry in the Wielandt chapter.
