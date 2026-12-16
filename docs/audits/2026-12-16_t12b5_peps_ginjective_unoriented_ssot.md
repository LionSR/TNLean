# Audit: Wave T-12b5 — Collapse Unoriented GInjective and Multiplicity Stacks onto SemiRegular

**Date:** 2026-12-16
**Scope:** `TNLean/PEPS/ParentHamiltonian/GInjective/`, `TNLean/PEPS/Injectivity/Multiplicity/`, `TNLean/PEPS/ParentHamiltonian/SemiRegular/`

## Summary

Completes Wave T-6a (`docs/audits/2026-12-15_t6a_semiregular_oriented_unification.md`) by retiring
the remaining unoriented (`o := fun _ ↦ false`) and dimension-multiplicity (`m := d`) duplicate
open-contraction, internal-support, and copy-transport modules in
`TNLean/PEPS/ParentHamiltonian/GInjective/` and `TNLean/PEPS/Injectivity/Multiplicity/`, while
relocating the few orientation-independent helpers directly into
`TNLean/PEPS/ParentHamiltonian/SemiRegular/`.

## Deleted Files (7 superseded Lean modules + 1 superseded blueprint subchapter)

1. `TNLean/PEPS/Injectivity/Multiplicity/GraphOpenAveragingBondState.lean`
2. `TNLean/PEPS/ParentHamiltonian/GInjective/GraphOpenSemiRegularSupport.lean`
3. `TNLean/PEPS/ParentHamiltonian/GInjective/GraphOpenBondFactors.lean`
4. `TNLean/PEPS/ParentHamiltonian/GInjective/GraphRepeatedParentSupport.lean`
5. `TNLean/PEPS/ParentHamiltonian/GInjective/GraphOpenBondRangeSupport.lean`
6. `TNLean/PEPS/ParentHamiltonian/GInjective/GraphOpenCopyTransport.lean`
7. `TNLean/PEPS/ParentHamiltonian/GInjective/GraphOpenMultiplicityTransport.lean`
8. `blueprint/src/chapter/ch24_peps_graph_open_averaging_bond_state.tex`

## Relocated Orientation-Independent Declarations (7 moved cleanly, same names)

- `prod_region_incident_eq_internal_boundary` → `SemiRegular/GraphOrientedAveragingBondState.lean`
- `graphRegionInternalBondSlice`, `regionInternalBondSlice`,
  `regionInternalBondSlice_openRegionWeight`, `regionInternalBondSlice_regionSliceMap_update`,
  `regionParentGroundSpace_mem_product_range_of_internal_slices` →
  `SemiRegular/GraphOrientedBondRangeSupport.lean`
- `graphRegionCopyMatrix` → `SemiRegular/GraphOrientedCopyTransport.lean`

## Retired Unoriented and `m := d` Declarations (no `@[deprecated]` aliases)

Per TNLean's no-alias policy (`CLAUDE.md`, `docs/project_conventions.md`), all superseded
unoriented (`o := fun _ ↦ false`) and `m := d` specializations were retired without deprecated
aliases:

- **Open averaging contractions & factors** (`GraphOpenAveragingBondState`, `GraphOpenBondFactors`,
  and the three dead `*_false` bridge lemmas in `GraphOrientedAveragingBondState`):
  `graphOpenAveragingBondState`, `graphOpenRegionNetwork_dressedAveragingSite_coherent`,
  `graphOpenBondRegrouping_dressedAveragingSite`, `graphOpenRegionNetwork_averagingSite_coherent`,
  `openRegionWeight_groupBondTensor_dressedAveragingSite`, `graphOpenBoundaryFactor`,
  `graphOpenInternalFactor`, `graphOpenBondCoordinates`, `graphOpenBondCoordinates_eq_sum_prod`,
  `graphOrientedOpenBoundaryFactor_false`, `graphOrientedOpenInternalFactor_false`,
  `graphOrientedOpenBondCoordinates_false` → `SemiRegular/GraphOrientedAveragingBondState.lean`
  at `o := fun _ ↦ false`.
- **Internal bond support & repeated parent support** (`GraphOpenSemiRegularSupport`,
  `GraphRepeatedParentSupport`, `GraphOpenBondRangeSupport`):
  `graphOpenAveragingBoundaryCoefficient`, `graphRegionInternalBondSlice_dressedAveragingSite`,
  `graphRegionInternalBondSlice_blockFourthRootWeight`,
  `regionInternalBondSlice_mem_matchingSectorRange`,
  `apply_eq_zero_of_mem_product_matchingSectorRange`,
  `regionGroundSpace_apply_eq_zero_of_internal_sector_ne`,
  `regionParentGroundSpace_apply_eq_zero_of_sector_ne`,
  `regionParentGroundSpace_mem_product_matchingSectorRange`, `graphDressedAveragingSite_one`,
  `graphRegionInternalBondSlice_multiplicityRestored_mem_range`,
  `regionInternalBondSlice_mem_fullMultiplicityRange`,
  `regionParentGroundSpace_mem_product_fullMultiplicityRange`,
  `graphRegionInternalBondSlice_mem_range_of_factors`,
  `regionInternalBondSlice_mem_range_of_factors`,
  `regionParentGroundSpace_mem_product_range_of_factors` →
  `SemiRegular/GraphOrientedBondRangeSupport.lean` and
  `SemiRegular/OrientedCopyParentTransport.lean` at `o := fun _ ↦ false`.
- **Open copy & multiplicity transport** (`GraphOpenCopyTransport`,
  `GraphOpenMultiplicityTransport`):
  `graphOpenInternalFactor_copy{,_adjoint}`, `graphOpenBoundaryFactor_copy{,_adjoint}`,
  `graphRegionCopyMatrix_{open,adjoint_open}`, `graphRegionMultiplicityMatrix`,
  `graphOpenInternalFactor_multiplicity{,_adjoint}`,
  `graphOpenBoundaryFactor_multiplicity{,_adjoint}`,
  `graphRegionMultiplicityMatrix_{open,adjoint_open}` →
  `SemiRegular/GraphOrientedCopyTransport.lean` at `o := fun _ ↦ false` (and `m := d`).

## Retained Non-Duplicate Module

- `TNLean/PEPS/Injectivity/GInjective/TorusIncidentGInjectivity.lean` was audited and retained:
  it lives in the lower `PEPS/Injectivity/` layer, serves six live callers (including
  `PEPS/Injectivity/TorusCharge/SemiRegularTorusChargeBraid.lean` and five `ParentHamiltonian/Torus`
  modules), uses `regularLegRepresentation` (rather than `graphOrientedIncidentRepresentation`),
  and provides `torusGClosure_one_eq_stateCoeff_torusIncidentSite`.
