# Audit Note: Wave `T-7a1a` — Multi-Block Slice-Adjoint & Action-L-Matrix Unification

**Date:** 2026-12-15  
**Scope:** `TNLean/MPS/Symmetry/MPOSymmetry/MixedPath/{MPO,Joint}/`

## Summary

Eliminated the parallel single-block vs. multi-block and scalar-Gram vs. matrix-Gram slice-adjoint
and unit-channel `actionLMatrix` duplication across `MixedPath`:

1. **Unified raw-Gram-sum core (`MixedEndpointSliceAdjointDerivation.lean`):**
   - Hoisted `blockSliceAdjointM` and `blockSliceAdjointN` (previously defined in
     `JointBlockSliceAdjoint.lean`) together with general raw-Gram-sum theorems
     `blockSliceAdjointN_mul_transpose_blockSliceAdjointM_of_gramSum` and
     `transpose_blockSliceAdjointM_mul_blockSliceAdjointN_of_gramSum`.
   - Re-derived the single-block (`s = 1`) public declarations `sliceAdjointM`, `sliceAdjointN`,
     `sliceAdjointN_mul_transpose_sliceAdjointM_eq_one`, and
     `transpose_sliceAdjointM_mul_sliceAdjointN_eq_one` as thin specializations of the unified
     multi-block core, preserving every public name and signature verbatim.
2. **Unified matrix-Gram `actionLMatrix` factorization (`MixedEndpointFusionAdjoint.lean`):**
   - Relocated `blockActionLMatrix_eq_mul_blockSliceAdjointM` from the deleted
     `JointBlockGramAdjoint.lean`.
   - Derived `blockActionLMatrix_eq_smul_blockSliceAdjointM` as the scalar `R = ρ • 1`
     specialization and `actionLMatrix_eq_smul_sliceAdjointM` as its `s = 1` specialization.
3. **Consolidated joint Gram/slice-adjoint module (`JointBlockSliceAdjoint.lean` &
   `JointMixedWeakHopfRealization.lean`):**
   - Delegated the four joint scalar-Gram `blockSliceAdjoint*` theorems to the unified
     `*_of_gramSum` theorems in `MixedEndpointSliceAdjointDerivation.lean`.
   - Relocated `blockSliceAdjointM_eq_smul_iff_gram_eq_smul`,
     `dualBlockEndpointGaugeData_of_blockActionLMatrix_gram`, and
     `exists_multTwo_matching_actionLMatrix_not_blockSliceAdjointM_smul` into
     `JointBlockSliceAdjoint.lean`, and collapsed `dualBlockEndpointGaugeData_of_blockActionLMatrix`
     onto `dualBlockEndpointGaugeData_of_blockActionLMatrix_gram`.
   - Relocated `JointMixedFusionData.ofBlockActionLMatrixGram` into
     `JointMixedWeakHopfRealization.lean` and collapsed
     `JointMixedFusionData.ofBlockActionLMatrix` onto it.
   - Deleted `TNLean/MPS/Symmetry/MPOSymmetry/MixedPath/Joint/JointBlockGramAdjoint.lean` (−625 LOC)
     without retaining deprecated compatibility aliases, per `docs/project_conventions.md`.

## Public Declaration Disposition

| Declaration | Previous Module | New Canonical Module |
|-------------|-----------------|----------------------|
| `blockSliceAdjointM`, `blockSliceAdjointN` | `Joint/JointBlockSliceAdjoint` | `MPO/MixedEndpointSliceAdjointDerivation` |
| `blockActionLMatrix_eq_mul_blockSliceAdjointM` | `Joint/JointBlockGramAdjoint` | `MPO/MixedEndpointFusionAdjoint` |
| `blockActionLMatrix_eq_smul_blockSliceAdjointM` | `Joint/JointBlockSliceAdjoint` | `MPO/MixedEndpointFusionAdjoint` |
| `blockSliceAdjointM_eq_smul_iff_gram_eq_smul` | `Joint/JointBlockGramAdjoint` | `Joint/JointBlockSliceAdjoint` |
| `dualBlockEndpointGaugeData_of_blockActionLMatrix_gram` | `Joint/JointBlockGramAdjoint` | `Joint/JointBlockSliceAdjoint` |
| `exists_multTwo_matching_actionLMatrix_not_blockSliceAdjointM_smul` | `Joint/JointBlockGramAdjoint` | `Joint/JointBlockSliceAdjoint` |
| `JointMixedFusionData.ofBlockActionLMatrixGram` | `Joint/JointBlockGramAdjoint` | `Joint/JointMixedWeakHopfRealization` |

All single-block `sliceAdjoint*` and `actionLMatrix_eq_smul_sliceAdjointM` declarations keep their
exact names, namespaces, modules, and type signatures.
