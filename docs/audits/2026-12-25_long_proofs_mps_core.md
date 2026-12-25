# Long proofs in the MPS core

Proofs of 60 to 180 lines in `MPS/Tensor/`, `MPS/Transfer/`, `MPS/RFP/` and `MPS/CanonicalForm/` were
read for general results that already contain the argument, and for arguments written out in several
files.

## Arguments that occurred in several places

- **Convergence of powers to a projection.** If `a p = p a = p` and `p` is idempotent, then
  `(a - p) ^ n = a ^ n - p` for `n ≠ 0`, and a bound on the spectral radius of `a - p` gives a
  geometric bound. `Algebra/PowerConvergence.lean` states this once. The transfer-map decay in
  `Spectrum/QuantitativeGap.lean`, the fixed-point approximation and the correlation functions use it.
- **Peripheral spectrum of an irreducible left-canonical tensor.**
  `exists_peripheralEigenvalues_mapLM_eq_setOf_pow_eq_one` gives the period `m` with peripheral
  spectrum `{μ | μ ^ m = 1}`. The blocking theorem passed to the adjoint map in a weighted inner
  product and took a common power of the peripheral eigenvalues. `SectorNormalization.lean` and
  `LeftCanonical.lean` had rebuilt the period in the same way.
- **Adjoint maps.** The spectrum of the adjoint family and the adjoint of a blocked map come from
  `Kraus.peripheralEigenvalues_mapLM_conjTranspose` and the trace adjoint of
  `Kraus.transferMap_block`. The files on cyclic sectors constructed a Frobenius inner product each
  time.
- **Perron eigenvectors and gauges.** The unital, left-canonical and diagonal gauges are the general
  spectral gauge of QICLean, applied to the tensor or to its adjoint family.
- **Cyclic path sum.** `trace_evalWord_eq_sum_cyclic` is `Matrix.trace_ofFn_prod_eq_sum_cyclic`.

## Changed statement

`exists_block_isPrimitive_of_TP_of_isIrreducibleFamily` assumed the positivity of the bond dimension
twice, as `[NeZero D]` and as `0 < D`. The second hypothesis is removed.

## Removed declarations

These had no reference in Lean, the blueprint, the documentation or the scripts.

| Removed | Replacement |
|---------|-------------|
| `MPOTensor.mul_firstSiteMatrix_apply` | none; `firstSiteMatrix_mul_apply` is the form in use |
| `MPOTensor.sum_mul_trace_eq_trace_sum_smul` | none; linearity of the trace |
| `MPSTensor.pos_of_wordTupleSpanTop_one` | none |
| `TNLean.MPS.AreaLaw.Hastings.trace_cutProductState_mul_of_isSupportedOn_left` | `trace_cutProductState_mul_mul` with the right operator equal to one |
| `TNLean.MPS.CanonicalForm.preservesCorner_of_adjoint_fixed_projection` | none; `MPSTensor.commutes_letters_of_adjoint_fixed_projection` gives the commutation it used |

## Read and left as it is

- `isNBlkInjective_succ_of_cyclicSector_ne` and `exists_cyclic_wordSpan_eq_of_isPeriodic`: the length
  is the quantitative count of words.
- `exists_sector_form`: a construction whose steps are specific to the result.
- `exists_isIsometryOn_mul` and `exists_coeff_eq_of_cutRank_le`: constructions whose steps are
  specific to the result.
- `IsOpenMPS.extend_interval_by_configuration` and a common form of the gauge data in
  `StringOrderAux.lean` can be shortened further. Another open pull request edits these files.
