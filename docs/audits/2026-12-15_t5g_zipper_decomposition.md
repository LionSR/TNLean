# Audit: Back `ZipperDecomposition` by `IsBiorthogonalDecomposition`

Date: 2026-12-15

## Summary

Eliminates the duplicated exact-decomposition fields and intertwining lemmas on
`MPSTensor.ZipperDecomposition` by backing it directly with
`MPSTensor.IsBiorthogonalDecomposition`:

1. Generalized `MPSTensor.IsBiorthogonalDecomposition.{analysis_mul_letter, letter_mul_synthesis, cross_intertwines}` in
   `TNLean/MPS/Operator/Boundary/BoundaryDecompositionIntertwining.lean` from `MPSTensor d`
   to polymorphic `MPTensor α` so they apply directly to both state (`Fin d`) and operator
   (`Fin d × Fin d`) alphabets.
2. Refactored `MPSTensor.ZipperDecomposition` in
   `TNLean/MPS/Operator/Fusion/ZipperUniqueness.lean` to store
   `isBiorthogonal : IsBiorthogonalDecomposition B (fun q ↦ C q.1) (fun q ↦ V q.1 q.2) (fun q ↦ W q.1 q.2)`
   in place of the three duplicate fields (`V_mul_W_self`, `V_mul_W_of_ne`, `decomp`).
3. Retired the five duplicate declarations in `ZipperUniqueness.lean` onto
   `IsBiorthogonalDecomposition`:
   - `MPSTensor.ZipperDecomposition.V_mul` → `IsBiorthogonalDecomposition.analysis_mul_letter`
   - `MPSTensor.ZipperDecomposition.mul_W` → `IsBiorthogonalDecomposition.letter_mul_synthesis`
   - `MPSTensor.ZipperDecomposition.intertwines` → `IsBiorthogonalDecomposition.cross_intertwines`
   - private helpers `V_mul_sum` and `sum_mul_W`
4. Simplified `IsBiorthogonalDecomposition.toZipperDecomposition` in
   `TNLean/MPS/FundamentalTheorem/Zipper/BoundaryZipperUniqueness.lean` and migrated the
   sole external caller of `V_mul`/`mul_W` in
   `TNLean/MPS/MPDO/MPOAction/BoundaryActionLMatrixGauge.lean`.

No `@[deprecated]` aliases are retained because TNLean does not keep compatibility wrappers
for retired duplicates and no blueprint entries reference the retired helper lemmas.
