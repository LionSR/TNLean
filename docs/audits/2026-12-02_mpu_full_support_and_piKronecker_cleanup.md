# MPU Full-Support, Stabilization, `piKronecker`, and Dead-Code Cleanup Audit (2026-12-02)

Records every TNLean declaration removed (without compatibility aliases, per
`docs/project_conventions.md`) during the Debt D13 (`HasFullSupport` and
`normalizedTransferStabilization_fin_one` deletion), Debt D11 (`LemmaC5CaseI`
`piKronecker` consolidation), and zero-reference dead-code sweep.

Addresses `#4529`.

## Pillar 2 — Debt D13: `HasFullSupport` and `normalizedTransferStabilization_fin_one`

All fifteen removed public declarations lived across `TNLean/MPS/CanonicalForm/SimpleMPU/`
and `TNLean/MPS/MPU/CanonicalForm/`. All non-`Archive` call sites, blueprint
`\lean{...}` / `\uses{...}` tags, and paper-gap notes have been updated.

| Removed declaration | Source module | Replacement |
|---|---|---|
| `MPTensor.CanonicalFormData.HasFullSupport` | `SimpleMPU/FullSupport.lean` | `∑ k, data.dim k = D` directly |
| `MPTensor.CanonicalFormData.hasFullSupport_block` | `SimpleMPU/FullSupport.lean` | Definitional (`(data.block p hp).dim = data.dim`); pass `∑ k, data.dim k = D` directly |
| `MPTensor.CanonicalFormData.hasFullSupport_reindexPhysical` | `SimpleMPU/FullSupport.lean` | Definitional (`(data.reindexPhysical e).dim = data.dim`); pass `∑ k, data.dim k = D` directly |
| `MPSTensor.CanonicalFormIIData.hasFullSupport_cast` | `SimpleMPU/FullSupport.lean` | `MPSTensor.CanonicalFormIIData.ofEq` (keeps `r`, `dim`, `weights`, `blocks`, `ambient_coisometry` definitionally unchanged across `A = B`) |
| `MPOTensor.IsMPUCanonicalFormII.hasFullSupport` | `SimpleMPU/FullSupport.lean` | `MPOTensor.IsMPUCanonicalFormII.fullSupport_eq` |
| `MPOTensor.hasFullSupport_blockOpCFIIData` | `SimpleMPU/FullSupport.lean` | Definitional via `MPSTensor.CanonicalFormIIData.ofEq`; pass `hU.fullSupport_eq` directly |
| `MPOTensor.hasFullSupport_normalizedDiagonalLiftCFIIData` | `MPU/CanonicalForm/PhysicalAncilla.lean` | Definitional (`r`/`dim` unchanged); pass `∑ k, data.dim k = D` directly |
| `MPOTensor.hasFullSupport_tensorPhysicalIdCFIIData` | `MPU/CanonicalForm/PhysicalAncilla.lean` | Definitional via `MPSTensor.CanonicalFormIIData.ofEq`; pass `hU.fullSupport_eq` directly |
| `MPSTensor.CanonicalFormIIData.hasFullSupport_physicalAdjointNormalizedFlattening` | `MPU/CanonicalForm/PhysicalAdjointCanonicalForm.lean` | Definitional (`r`/`dim` unchanged); pass `∑ k, data.dim k = D` directly |
| `MPSTensor.CanonicalFormIIData.hasFullSupport_mapStar` | `MPU/CanonicalForm/ConjugateTransposeCanonicalForm.lean` | Definitional (`data.mapStar.dim = data.dim`); pass `∑ k, data.dim k = D` directly |
| `MPSTensor.CanonicalFormIIData.hasFullSupport_mapStarNormalizedFlattening` | `MPU/CanonicalForm/ConjugateTransposeCanonicalForm.lean` | Definitional (`r`/`dim` unchanged); `fullSupport_eq` field of `MPOTensor.IsMPUCanonicalFormII.mapStar` |
| `MPSTensor.CanonicalFormIIData.hasFullSupport_physicalTransposeNormalizedFlattening` | `MPU/CanonicalForm/ConjugateTransposeCanonicalForm.lean` | Definitional (`r`/`dim` unchanged); `fullSupport_eq` field of `MPOTensor.IsMPUCanonicalFormII.physicalTransposeTensor` |
| `MPSTensor.CanonicalFormIIData.hasFullSupport_tensorProduct` | `MPU/CanonicalForm/TensorProductCanonicalForm.lean` | Direct double-sum calculation (`Equiv.sum_comp`, `Fintype.sum_prod_type`, `Fintype.sum_mul_sum`), inlined in `MPOTensor.IsMPUCanonicalFormII.tensorProduct` |
| `MPOTensor.hasFullSupport_tensorProductCFIIData` | `MPU/CanonicalForm/TensorProductCanonicalForm.lean` | Inlined via `MPSTensor.CanonicalFormIIData.ofEq` in `MPOTensor.IsMPUCanonicalFormII.tensorProduct` |
| `MPOTensor.IsMPU.normalizedTransferStabilization_fin_one` | `SimpleMPU/TransferStabilization.lean` | Unified `MPOTensor.IsMPU.normalizedTransferStabilization` for all `[NeZero D]` at bound `max (D * D - 1) 1` (`MPOTensor.IsMPU.normalized_transfer_matrix_eq_one_fin_one` is retained for `E = 1` at `D = 1`) |

Four dedicated blueprint nodes in `blueprint/src/chapter/ch28_mpu.tex`
(`def:mpu_full_support`, `thm:mpu_full_support_blocking`,
`thm:mpu_full_support_reindexing`, and `thm:mpu_physical_adjoint_full_support`)
were deleted alongside these declarations, and `MPSTensor.CanonicalFormIIData.ofEq`
was tagged on `def:mpu_cfii_blocking_reindexing`.

## Pillar 3 — Debt D11 (`LemmaC5CaseI`) and Zero-Reference Dead-Code Sweep

| Removed declaration | Source module | Replacement |
|---|---|---|
| `MPOTensor.sitewise_prod_conjTranspose_mul_self` | `MPDO/CyclicActiveSector/LemmaC5CaseI.lean` | `Matrix.IsIsometry.piKronecker` (`QICLean/Algebra/Kronecker/PiKronecker.lean`) on `Matrix.piKronecker fun _ : Fin N ↦ U` |
| `MPOTensor.doubleLayerTensor_reindexPhysical_eq` | `SimpleMPU/DoubleLayerContraction.lean` | Zero callers and zero blueprint references; coordinatewise identity `MPOTensor.doubleLayerTensor_reindexPhysical` retained |
| `MPOTensor.contractPhysical_reindexPhysical` | `SimpleMPU/DoubleLayerContraction.lean` | Zero live callers (used only by dead `residualSlice_reindexPhysical`) and zero blueprint references |
| `MPOTensor.normalizedDiagonal_reindexPhysical` | `SimpleMPU/DoubleLayerContraction.lean` | Zero live callers (used only by dead `residualSlice_reindexPhysical`) and zero blueprint references |
| `MPOTensor.residualSlice_reindexPhysical` | `SimpleMPU/DoubleLayerContraction.lean` | Zero callers and zero blueprint references |
| `MPOTensor.normalizedDiagonal_doubleLayerTensor_reindexPhysical` | `MPU/Symmetry/TimeReversal/TimeReversalMPSClass.lean` | Zero callers and zero blueprint references |

Additionally, six unreferenced `private theorem`s were deleted from
`TNLean/MPS/ParentHamiltonian/ParentInteraction/Transport.lean`:
`cyclic_offset_window_site_lt`,
`extractWindow_replaceWindow_of_cyclic_windows_disjoint`,
`replaceWindow_commute_of_cyclic_windows_disjoint`,
`linearMap_apply_eq_sum`,
`scalar_sum_comm`, and
`separateLinearMap_apply_commute`.
