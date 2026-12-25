# Fundamental theorem for arbitrary tensors: duplicates and blueprint entries

Eight files of `TNLean/MPS/FundamentalTheorem/Arbitrary` had no declaration cited in
the blueprint. Their conclusions now have entries in Chapter 25
(`ch25_asymmetric_ft_arbitrary_structure.tex`, `ch25_asymmetric_ft_arbitrary_states.tex`).
Declarations that repeated a stronger result were removed:

| Removed | Use instead |
|---|---|
| `MPSTensor.trace_pow_eq_sum_roots_charpoly`, `TNLean.MPS.MixedTransferSpectrum.trace_pow_eq_sum_charpoly_roots` | `Matrix.trace_pow_eq_sum_roots_charpoly` |
| `TNLean.MPS.MixedTransferSpectrum.trace_pow_eq_sum_finset`, `TNLean.MPS.MixedTransferSpectrum.multiset_map_sum_eq_sum_toFinset_count` | `Matrix.trace_pow_eq_sum_roots_charpoly` with Mathlib's `Finset.sum_multiset_map_count` |
| `TNLean.MPS.MixedTransferSpectrum.charpoly_rootMultiplicity_eq_of_forall_trace_pow_eq_ge_two` | `Matrix.rootMultiplicity_charpoly_eq_of_forall_le_trace_pow_eq`, for any starting exponent |
| `TNLean.MPS.MixedTransferSpectrum.trace_eq_of_forall_trace_pow_eq_ge_two` | `Matrix.trace_eq_of_forall_le_trace_pow_eq`, for any starting exponent |
| `MPSTensor.IsPeriodic.pow_eq_one_of_mem_gaugeScalars` | `MPSTensor.IsSpectrallyPeriodic.pow_eq_one_of_mem_gaugeScalars`, through `IsPeriodic.isSpectrallyPeriodic` |
| `MPSTensor.pow_length_mul_trace_evalWord_eq_of_mem_gaugeScalars` | `MPSTensor.IsGaugeRelated.trace_evalWord_eq` with `Kraus.evalWord_smul` |
| `MPSTensor.gaugePhaseEquiv_iff_exists_ne_zero_and_isGaugeRelated_smul` | `MPSTensor.scalarGaugeEquiv_iff_isGaugeRelated_smul` for the named scalar; it had no user |
| `MPSTensor.exists_ne_zero_and_exists_mem_unitaryGroup_eq_smul` | `MPSTensor.exists_unitaryConj_of_gaugePhase_data_of_unital_irreducible` with phase one |
| `MPSTensor.norm_eq_one_and_exists_pos_mem_unitaryGroup_eq_smul_of_leftCanonical` | `MPSTensor.exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible`; the phase of the scalar goes into the unitary |

`MPSTensor.forall_exists_isGaugeRelated_smul_of_eventually_statesDependentAt` assumed that both
families of factors are nonempty. It now assumes only that both or neither are, and the
theorem for eventually proportional states is its corollary.

## Compression and word modules

A second pass covered the declarations of `Arbitrary`, `Compression` and `WordModule` that no
Lean file, blueprint entry or document mentioned. The conclusions among them now have
blueprint entries: Schur's lemma for irreducible tensors, `W_b V_{b'} = 0` for distinct slots,
the ranges of split compressions with repeated blocks, traces along an invariant flag, the
finite tests for equal states and for a reduction pair, and weighted block sums with equal
states. The remaining ones were steps or restatements without a caller and were removed:

| Removed | Use instead |
|---|---|
| `MPSTensor.sameMPV₂Pos_smul_iff` | the definition of `SameMPV₂Pos` with `MPSTensor.mpv_smul` |
| `MPSTensor.trace_evalWord_moduleTensor` | `MPSTensor.nonempty_linearEquiv_wordModule_moduleTensor` with `traceWord_congr` and `traceWord_wordModule` |
| `MPSTensor.traceChar_wordModule_ofWord` | `MPSTensor.traceWord_wordModule`, the same statement |
| `MPSTensor.oneSlotPos` | the `Sum.elim` expression it abbreviated |
| `MPSTensor.MultiBlockCompression.conjMatrix_evalWord_eq_zero_of_lt` | `Matrix.blockTriangular_evalWord` with `evalWord_conjMatrix` |
| `Matrix.transpose_ofUnits` | none needed; the examples pass `Matrix.transposeUnits` directly to `MultiBlockCompression.ofUnits` |
| `MPSTensor.MultiBlockCompression.ofReindexPhysical` | the fields of the datum, evaluated at the relabelled letter |
| `MPSTensor.MultiBlockCompression.ofTargetEq_z` | `rfl` |
| `MPSTensor.blockEntry_eq_submatrix` | the definition of `blockEntry` |
| `MPSTensor.MultiBlockCompression.exists_blockEntry_eq_smul_of_intertwines` | `MPSTensor.exists_eq_smul_of_intertwines` applied to `MultiBlockCompression.blockEntry_intertwines` |
| `MPSTensor.MultiBlockCompression.blockEntry_eq_zero_of_mem_gaugeClass_of_notMem`, `MPSTensor.MultiBlockCompression.blockEntry_eq_zero_of_notMem_gaugeClass_of_mem` | `MPSTensor.MultiBlockCompression.blockEntry_eq_zero_of_not_isGaugeRelated` with `MPSTensor.mem_gaugeClass` |
| `MPSTensor.MultiBlockCompression.matching_inl_iff` | `MPSTensor.MultiBlockCompression.isLeft_slotMatching_iff` |

The theorem on weighted block sums no longer needs equal bond dimensions
(`MPSTensor.isGaugeRelated_toTensorFromBlocks_of_sameMPV₂Pos`). It gives the fundamental theorem
without blocking and the equal case in canonical form in the wording of arXiv:2011.12127, lines
1911–1918 and 1896–1900.
