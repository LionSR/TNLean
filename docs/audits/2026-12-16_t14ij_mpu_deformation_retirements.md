# Audit: Wave T-14ij — MPU Supplied-Window / Canonical IndexContinuity & Single-Block TP Deformation Retirements

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/MPU/{QuasiLocal,Index}/`, `TNLean/MPS/ParentHamiltonian/{Deformation,BulkObservable}/`, `blueprint/src/chapter/`, `docs/paper-gaps/`

## Summary

Wave T-14ij combines Waves T-14i (`MPS/MPU/{QuasiLocal,Index}`) and T-14j
(`MPS/ParentHamiltonian/Deformation`) into a single cleanup removing 636 net LOC overall
(499 net Lean LOC, 237 net blueprint LOC) across three deleted Lean modules and one deleted
blueprint subfile while preserving every general theorem, dual-orientation unital result,
and faithful blueprint claim:

1. **T-14i (`MPS/MPU/{QuasiLocal,Index}`):**
   - Deleted `TNLean/MPS/MPU/QuasiLocal/TwoSiteSuppliedWindow.lean` (196L, zero Lean callers
     outside the generated aggregator), superseded by `FiniteWindowSupport.lean` and
     `QuasiLocalAction.lean`.
   - Deleted `TNLean/MPS/MPU/Index/IndexContinuity.lean` (133L): relocated its three general
     rank-semicontinuity helpers (`MPOTensor.lowerSemicontinuous_rightRank`,
     `MPOTensor.lowerSemicontinuous_leftRank`, `MPOTensor.sourceRanks_const_of_fixed_product`,
     generalized from `[Fintype α]` to `[Finite α]` to satisfy `linter.unusedFintypeInType`)
     into `TNLean/MPS/MPU/Index/GeneralIndexContinuity.lean`, and retired the two
     canonical-form-II-only theorems (`MPOTensor.IsMPUCanonicalFormII.sourceRanks_blockOp_pow_four_const`,
     `MPOTensor.IsMPUCanonicalFormII.index_const_of_continuous`) together with the one-line
     wrapper `MPOTensor.sourceRanks_blockOp_const_of_fixed_product`, all strictly subsumed by
     `GeneralIndexContinuity.lean`.
2. **T-14j (`MPS/ParentHamiltonian/Deformation`, `BulkObservable`):**
   - Deleted `TNLean/MPS/ParentHamiltonian/Deformation/InjectiveIsometricDeformationSymmetry.lean`
     (244L, sole caller `IsometricDeformationSymmetry.lean`).
   - Retired all 10 single-block trace-preserving (`_of_isOnSiteSymmetric_of_isTP`) stepping
     stones across `InjectiveIsometricDeformationSymmetry.lean` (4 theorems) and
     `IsometricDeformationSymmetry.lean` (6 theorems), strictly superseded by the one-or-several-block
     phase-invariant trace-preserving development in `BlockIsometricDeformationSymmetry.lean`.
   - Folded the surviving dual-orientation **unital** (`Kraus.mapLM A 1 = 1`) single-block
     virtual-unitary and polar-covariance theorems (`exists_unitary_virtual_of_isOnSiteSymmetric`,
     `exists_blockPhysicalMatrix_unitary_covariance_of_isOnSiteSymmetric`,
     `commute_leftPolarPhysicalFactor_of_isOnSiteSymmetric`,
     `exists_isometricDeformationBlocks_unitary_covariance_of_isOnSiteSymmetric`) cleanly into
     `IsometricDeformationSymmetry.lean`, preserving full blueprint faithfulness for
     `thm:injective_isometric_deformation_derived_covariance` and
     `thm:injective_isometric_deformation_parent_symmetry`.
   - Added explicit direct imports of `TNLean.MPS.Transfer.Irreducible.UnitaryGauge` and
     `TNLean.MPS.Transfer.Irreducible.PeriodicRotation` to
     `BlockIsometricDeformationSymmetry.lean` (previously inherited transitively via
     `IsometricDeformationSymmetry` → `InjectiveIsometricDeformationSymmetry`).
   - Removed the unused `import TNLean.MPS.ParentHamiltonian.Deformation.IsometricDeformationSymmetry`
     from `TNLean/MPS/ParentHamiltonian/BulkObservable/BulkObservableCommutator.lean` and
     imported `TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian` directly for
     `parentChainInteraction` and `toEuclideanLin_toMatrix'_parentInteraction`.

## Deleted Files (3 Lean + 1 Blueprint `.tex`)

1. `TNLean/MPS/MPU/QuasiLocal/TwoSiteSuppliedWindow.lean` (196L) — retired supplied-window
   coordinate wrappers (`twoSiteSuppliedInputEquiv`, `twoSiteSuppliedOutputEquiv`,
   `twoSiteSuppliedHeisenbergMatrix`, `twoSiteSuppliedHeisenbergMatrix_intertwiner`,
   `twoSiteSuppliedHeisenbergMatrix_isUnitaryBetween`,
   `twoSiteSuppliedHeisenbergMatrix_conjugation`, `mpo_suppliedWindow_conjugation`).
   Superseded by `FiniteWindowSupport.lean` + `QuasiLocalAction.lean`.
2. `TNLean/MPS/MPU/Index/IndexContinuity.lean` (133L) — relocated the three rank-semicontinuity
   helpers into `GeneralIndexContinuity.lean`; retired `sourceRanks_blockOp_const_of_fixed_product`,
   `IsMPUCanonicalFormII.sourceRanks_blockOp_pow_four_const`, and
   `IsMPUCanonicalFormII.index_const_of_continuous`.
3. `TNLean/MPS/ParentHamiltonian/Deformation/InjectiveIsometricDeformationSymmetry.lean` (244L) —
   folded the four surviving unital single-block theorems into `IsometricDeformationSymmetry.lean`;
   retired the four single-block TP stepping stones (along with the six downstream TP parent
   theorems in `IsometricDeformationSymmetry.lean`).
4. `blueprint/src/chapter/ch28_mpu_supplied_window.tex` (95L) — removed the blueprint section
   corresponding to `TwoSiteSuppliedWindow.lean` (`sec:mpu_direct_supplied_window`,
   `def:mpu_supplied_window_coordinates`, `lem:mpu_direct_supplied_window_conjugation`).

## Blueprint, Paper-Gap, and Aggregator Updates

- `blueprint/src/chapter/ch28_mpu_symmetry_examples.tex`: removed `\input{chapter/ch28_mpu_supplied_window}`.
- `blueprint/src/chapter/ch28_mpu_fundamental_theorem.tex`: pruned the two canonical-form-II-only
  entries `thm:mpu_cfii_path_source_ranks` and `thm:mpu_cfii_path_index`; kept
  `lem:mpu_path_fixed_product_source_ranks` (pointing to the three relocated helpers in
  `GeneralIndexContinuity.lean`) and the unrestricted `prop:continuity-index` / `thm:mpu_path_index_constant`.
- `blueprint/src/chapter/ch13_parent_hamiltonian_spectral_gap_continuity.tex`: pruned the two
  retired single-block TP entries `thm:injective_isometric_deformation_tp_covariance` and
  `thm:injective_isometric_deformation_parent_symmetry_tp`, while preserving the two unital
  lemmas `thm:injective_isometric_deformation_derived_covariance` and
  `thm:injective_isometric_deformation_parent_symmetry` intact.
- `docs/paper-gaps/spc11_isometric_symmetry_unitary_virtual.tex`: updated the single-block
  section to reference `IsometricDeformationSymmetry.lean` for the dual unital canonical
  orientation and `BlockIsometricDeformationSymmetry.lean` for the printed trace-preserving
  orientation (one or several blocks, up to a phase).
- Regenerated `TNLean/MPS/MPU/QuasiLocal.lean`, `TNLean/MPS/MPU/Index.lean`, and
  `TNLean/MPS/ParentHamiltonian/Deformation.lean` via `scripts/generate_import_aggregators.py`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). All live
declarations (`lowerSemicontinuous_rightRank`, `lowerSemicontinuous_leftRank`,
`sourceRanks_const_of_fixed_product`, and the four unital single-block covariance theorems)
kept their exact namespaces and names in their new host modules.
