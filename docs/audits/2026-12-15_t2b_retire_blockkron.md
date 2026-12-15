# Audit: Wave T-2B — Retire `MPSTensor.blockKron` onto `Matrix.piKronecker`

Date: 2026-12-15  
Scope: Single Source of Truth retirement of `MPSTensor.blockKron` and its duplicate algebra lemmas across 36 TNLean `.lean` files and 3 blueprint `.tex` files (plus regression test for `#11298`).

Per `CLAUDE.md` and `docs/project_conventions.md`, TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations solely as `@[deprecated]` compatibility aliases. `MPSTensor.blockKron L P` was definitionally equal (`rfl`) to QICLean's `Matrix.piKronecker fun _ : Fin L ↦ P`.

## Retired Declarations

1. **`TNLean/MPS/Tensor/Physical/Blocking.lean`:**
   - `MPSTensor.blockKron` → `Matrix.piKronecker fun _ : Fin L ↦ P`
   - `MPSTensor.blockKron_apply` → `Matrix.piKronecker_apply`
   - `MPSTensor.blockKron_mul` → `Matrix.piKronecker_mul` (oriented `⊗K * ⊗L = ⊗(K * L)`)
   - `MPSTensor.blockKron_one` → `Matrix.piKronecker_one`
   - `MPSTensor.blockKron_smul` → `Matrix.piKronecker_smul` (with `Fintype.card_fin`)
   - `MPSTensor.blockKron_conjTranspose` → `Matrix.conjTranspose_piKronecker`
   - `MPSTensor.blockKron_mul_conjTranspose` → `Matrix.piKronecker_mem_unitaryGroup` / `Matrix.IsCoisometry.piKronecker`
2. **`TNLean/MPS/ParentHamiltonian/ParentInteraction/PhysicalDeformation.lean`:**
   - `MPSTensor.blockKron_eq_piKronecker` → `rfl` (no longer needed)
3. **`TNLean/MPS/ParentHamiltonian/Deformation/ParentHamiltonianSymmetry.lean` & `TNLean/MPS/Operator/PhysicalSector/PhysicalSectorProductTransport.lean`:**
   - `MPSTensor.blockKron_conjTranspose_mul_self` → `Matrix.piKronecker_mem_unitaryGroup` / `Matrix.IsIsometry.piKronecker`
   - `MPSTensor.blockKron_reindex_windowComplement` → unified with `MPOTensor.reindex_piKronecker_windowComplement` and generalized to arbitrary `{d e L N : ℕ}` in `TNLean/MPS/Operator/Simple/CommutingForm.lean` next to `MPOTensor.windowComplementEquiv`
4. **`TNLean/MPS/Examples/ControlledZ/ControlledZToffoliDisentangling.lean`:**
   - `ControlledZGauging.blockKron_isometry` → `Matrix.piKronecker_const_isometry`
5. **`TNLean/MPS/MPU/Equivalence/PhysicalMatrixSymmetryTransport.lean` (private helpers):**
   - Retired private `blockKron_unitary`, `blockKron_transpose`, `blockKron_map_star`, `sitewise_transpose` onto `Matrix.piKronecker_mem_unitaryGroup`, `Matrix.transpose_piKronecker`, and `sitewise_map_star`; renamed private `blockKron_involution` → `piKronecker_involution`.

## Additional Cleanups

- Added regression test in `scripts/test_lean_file_policies.py` for zero-argument `frozenset()` in `record_from_source` / `debt_from_source` (closes `#11298`).
- Updated `blueprint/src/chapter/{ch12_symmetry_spt,ch13_parent_hamiltonian_physical_deformation,ch29_controlled_z_relative_l}.tex` with zero duplicate `\lean{}` tags.
