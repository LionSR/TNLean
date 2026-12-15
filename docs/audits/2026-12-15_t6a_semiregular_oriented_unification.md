# Audit: Wave T-6a — Unified Oriented SemiRegular PEPS Parent-Hamiltonian Stack

**Date:** 2026-12-15
**Scope:** `TNLean/PEPS/ParentHamiltonian/SemiRegular/` (plus 4 `Reblocking/` callers and 2 shared helper modules)

## Summary

Collapses the parallel unoriented (`o := fun _ ↦ false`) semi-regular PEPS
parent-Hamiltonian transport stack onto the arbitrary-orientation (`o : Edge Γ → Bool`)
stack in `TNLean/PEPS/ParentHamiltonian/SemiRegular/`, preserving 100% of
mathematical generality (including generalizing the explicit positive-multiplicity
parent-kernel theorems and the explicit supplied-Fourier composition theorems to
arbitrary edge orientations `o`).

## Deleted Files (13 superseded unoriented Lean modules + 1 superseded blueprint chapter)

1. `TNLean/PEPS/ParentHamiltonian/SemiRegular/GraphCanonicalBondCoordinates.lean`
2. `TNLean/PEPS/ParentHamiltonian/SemiRegular/GraphAveragingGInjective.lean`
3. `TNLean/PEPS/ParentHamiltonian/SemiRegular/GraphOpenBondCoordinateTransport.lean`
4. `TNLean/PEPS/ParentHamiltonian/SemiRegular/CopyCanonicalLocalTransport.lean`
5. `TNLean/PEPS/ParentHamiltonian/SemiRegular/CopyCanonicalParentTransport.lean`
6. `TNLean/PEPS/ParentHamiltonian/SemiRegular/CopyWeightPhysicalTransport.lean`
7. `TNLean/PEPS/ParentHamiltonian/SemiRegular/PositiveMultiplicityParentTransport.lean`
8. `TNLean/PEPS/ParentHamiltonian/SemiRegular/GraphCoordinateCanonicalParentTransport.lean`
9. `TNLean/PEPS/ParentHamiltonian/SemiRegular/ArbitrarySemiRegularParentTransport.lean`
10. `TNLean/PEPS/ParentHamiltonian/SemiRegular/SemiRegularGInjectiveParentTransport.lean`
11. `TNLean/PEPS/ParentHamiltonian/SemiRegular/SemiRegularCanonicalLocalTransport.lean`
12. `TNLean/PEPS/ParentHamiltonian/SemiRegular/SemiRegularCanonicalParentTransport.lean`
13. `TNLean/PEPS/ParentHamiltonian/SemiRegular/SemiRegularFourierCanonicalParentTransport.lean`
14. `blueprint/src/chapter/ch24_peps_fourier_parent_transport.tex`

## Relocated Orientation-Independent Declarations (17 moved cleanly, same names)

- `regionBondPhysicalEquiv` → `SemiRegular/GraphBondRegionBlocks.lean`
- `mixedPhysicalProductMatrix_{mul,one}` → `GInjective/MixedPhysicalProductMap.lean`
- `bondCoordinateMatrix_{mul,one}` → `Injectivity/Multiplicity/BondCoordinateTransport.lean`
- `mul_conjTranspose_eq_one_of_representation_coordinates`, `representation_coordinates_conjTranspose` → `SemiRegular/GraphOrientedCoordinateTransport.lean`
- `graphNumberedVirtualConfigEquiv`, `graphNumberedVirtualCoeffEquiv`, `graphNumberedPhysicalCoeffEquiv` → `SemiRegular/GraphOrientedGInjective.lean`
- `numberedRegionCopyMatrix`, `regionOperatorBlock_fullMultiplicityBondMap_eq_smul` → `SemiRegular/OrientedCopyParentTransport.lean`
- `graphCopyWeight`, `graphCopyWeight_ne_zero`, `graphCopyWeightPhysicalEquiv`, `toMatrix_graphCopyWeightPhysicalEquiv` → `SemiRegular/OrientedCopyWeightPhysicalTransport.lean`
- `positiveMultiplicityParentMap` → `SemiRegular/OrientedCopyWeightPhysicalTransport.lean`
- `countedIncidentEnumeration` → `SemiRegular/ArbitraryOrientedSemiRegularParentTransport.lean`

## Retired Unoriented Public Declarations (no `@[deprecated]` aliases)

Per TNLean's no-alias policy (`CLAUDE.md`, `docs/project_conventions.md`), all
unoriented (`o := fun _ ↦ false`) and `m := d` specializations were retired and
migrated onto their oriented counterparts without deprecated aliases:

- **Averaging tensor & open bond space** (`GraphCanonicalBondCoordinates` & `GraphOrientedAveragingBondState`): `numberedGraphDressedAveragingTensor`, `graphOpenBondSpace`, `regionBondPhysicalEquiv_openRegionWeight`, `map_regionGroundSpace_eq_graphOpenBondSpace`, `regionBondPhysicalEquiv_mem_graphOpenBondSpace_iff`, `numberedGraphOrientedAveragingTensor_false`, `graphOrientedOpenBondSpace_false` → `numberedGraphOrientedAveragingTensor` / `graphOrientedOpenBondSpace` / `*_oriented` at `o := fun _ ↦ false`.
- **Incident G-injectivity** (`GraphAveragingGInjective`): `graphIncidentMatrix{,_one,_mul}`, `graphIncidentRepresentation{,_apply}`, `regularSiteMap_graphAveragingSite`, `isGInjective_graphAveragingSite`, `graphNumberedIncidentRepresentation{,_apply}`, `localTensorMap_numberedGraphDressedAveragingTensor_one`, `isGInjective_numberedGraphDressedAveragingTensor_one` → `graphOrientedIncidentMatrix*` / `graphOrientedIncidentRepresentation*` / `*_graphOrientedAveragingSite` / `*_numberedGraphOrientedAveragingTensor_one` at `o := fun _ ↦ false` (with `@[simp]` bridges `graphNativeTail_false` and `graphOrientedAveragingSite_one_false`). All 4 `Reblocking/` callers migrated directly.
- **Coordinate transport** (`GraphOpenBondCoordinateTransport`, `GraphCoordinateCanonicalParentTransport`): `graphBoundaryCoordinateMatrix`, `graphRegionCoordinateMatrix*`, `graphOpen{Boundary,Internal}Factor_coordinates`, `regionOperatorBlock_graphNumberedBondMatrix_coordinates_maps`, `graphNumberedBondMatrix_coordinates_*`, `map_regionParentGroundSpace_coordinates_eq`, `canonicalCoordinateParentEquiv`, `finrank_regionParentGroundSpace_coordinates_eq`, `map_ker_hamiltonian_ofPlace_coordinates_eq` → `graphOriented*` / `*_oriented_coordinates_*` / `canonicalOrientedCoordinateParentEquiv` at `o := fun _ ↦ false`.
- **Copy, multiplicity, and copy-weight transport** (`CopyCanonicalLocalTransport`, `CopyCanonicalParentTransport`, `CopyWeightPhysicalTransport`, `PositiveMultiplicityParentTransport`, `SemiRegularCanonicalLocalTransport`, `SemiRegularCanonicalParentTransport`): all unoriented and `m := d` specializations → `OrientedCopyParentTransport` & `OrientedCopyWeightPhysicalTransport` (with `map_regionParentGroundSpace_oriented_positiveMultiplicity_eq`, `finrank_regionParentGroundSpace_oriented_positiveMultiplicity_eq`, `map_ker_hamiltonian_ofPlace_oriented_positiveMultiplicity_eq` added in full orientation generality).
- **Arbitrary semi-regular, G-injective, and explicit Fourier parent equivalences** (`ArbitrarySemiRegularParentTransport`, `SemiRegularGInjectiveParentTransport`, `SemiRegularFourierCanonicalParentTransport`): all unoriented statements → `ArbitraryOrientedSemiRegularParentTransport` & `OrientedSemiRegularGInjectiveParentTransport` (with `orientedSemiRegularFourierParentMap` and its 4 parent-space/dimension/kernel theorems added in full orientation generality).
