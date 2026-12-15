# Audit Note: Wave `T-8b-1` — PEPS Regular Multigraph & Three-Block SSOT Collapse (Pillars 1–3)

**Date:** 2026-12-15  
**Scope:** `TNLean/PEPS/{Tensor/GraphState,Injectivity/Multiplicity,ParentHamiltonian/{Reblocking,Regular,ThreeBlock}}/`

## Summary

Eliminated three superseded PEPS regular/simple-graph/$w,h\ge 3$ stacks onto their directed-multigraph
and general-regional SSOT layers without retaining deprecated compatibility aliases (per
`docs/project_conventions.md`):

### Deleted Modules (25 Lean files, −4,827 gross LOC; 4 obsolete `.tex` subchapters)
- **Pillar 1 — Simple-Graph `RegularGraph*` & `w,h ≥ 3` Two-by-Two Support Stack (10 files, −2,290 LOC):**
  `GraphPhysicalMap.lean`, `RegularGraphBondBlocking.lean`, `GraphInsertedPhysicalSupport.lean`,
  `RegularGraphSurplusSite.lean`, `RegularGraphInsertedSurplus.lean`,
  `RegularTwoByTwoGraphCoordinates.lean`, `RegularTwoByTwoPhysicalBlocking.lean`,
  `RegularTwoByTwoOriginalTensor.lean`, `RegularTwoByTwoTwistedTensor.lean`,
  `TorusInsertedRegularBundles.lean` (subsumed by `RegularMultigraphPhysicalBlocking`,
  `RegularMultigraphSurplusSite`, `RegularTwoByTwoMultigraphFixedPoint`).
- **Pillar 2 — Simple-Graph `ParentHamiltonian/Regular/` Commutation & Three-Block Chain (14 files, −2,281 LOC):**
  `RegularRegionCommutingConstraints.lean`, `RegularOverlappingConstraints.lean`,
  `RegularConstraintProjectors.lean`, `RegularRegionOrbitCoordinates.lean`,
  `RegularRegionInvariantSpan.lean`, `RegularConstraintFixedSpaces.lean`,
  `RegularLiftedRegionRange.lean`, `RegularRegionalProjectorRange.lean`,
  `RegularCanonicalRegionProjector.lean`, `RegularIsometricRegionProjector.lean`,
  `RegularIsometricSiteImages.lean`, `RegularIsometricParentCommutation.lean`,
  `RegularLocalRegionIntersection.lean`, `ThreeBlockRegularIntersection.lean` (subsumed by
  `RegularMultigraphParentCommutation.lean`, upgraded multigraph `RegularRegionIntersection.lean`,
  and `ThreeBlockGInjectiveIntersection.lean`).
- **Pillar 3 — Special-Case `ThreeBlockOpenBoundaryContraction.lean` (1 file, −256 LOC):**
  Backed `openBoundarySpace` and `coreLiftedCutSpace_eq_openBoundarySpace` directly on
  `ThreeBlockOpenBoundaryRegional.lean` (`regionalBoundarySpace` at `R = coreVertices, C = exteriorBonds`).
- **Retired Blueprint Subchapters (4 `.tex` files):**
  `ch24_peps_commuting_regional_constraints.tex`, `ch24_peps_regular_graph_bond_blocking.tex`,
  `ch24_peps_regular_graph_surplus_site.tex`, `ch24_peps_two_by_two_physical_blocking.tex`.

### Relocated Live Declarations
| Declaration(s) | Previous Module | New Canonical Module |
|---|---|---|
| `regularBundleMatrix{,_apply,_blocking}` | `RegularGraphBondBlocking` | `RegularMultigraphPhysicalBlocking` |
| `IsGIsometric.exists_physicalSupportTransport` | `GraphInsertedPhysicalSupport` | `GIsometricSupportCoordinates` |
| `pairUnitBundleEquiv`, `regularBundleMatrix_unit_eq_paired` | `RegularTwoByTwoGraphCoordinates` / `TorusInsertedRegularBundles` | `RegularTwoByTwoMultigraphFixedPoint` |
| `twoByTwoPhysicalRegroupingIsometry{,_apply}`, `twoByTwoFineState` | `RegularTwoByTwoPhysicalBlocking` | `RegularTwoByTwoNonzero` |
| `torusGraphRegularLabels`, `torusGraphBondMatrix_leftRegular` | `TorusInsertedRegularBundles` | `TorusInsertedGraphNetwork` |
| `mulVec_mul_eq_self_iff_of_commute`, `list_prod_{isStarProjection,mulVec_eq_self_iff}_of_commute` | `RegularConstraintProjectors` | `ProductSiteProjectorCommutation` |
| `regularLegProjector_ne_zero` | `RegularIsometricSiteImages` | `RegularSiteGram` |
| `OpenBoundaryConfig`, `tail_mem_core`, `head_mem_core_iff`, `coreEndpoint_card`, `exteriorEndpoint_card`, `openBoundarySpace`, `coreLiftedCutSpace_eq_openBoundarySpace` | `ThreeBlockOpenBoundaryContraction` | `ThreeBlockOpenBoundaryRegional` |

Also upgraded `RegularRegionIntersection.lean` from simple graphs to arbitrary finite directed
multigraphs (`IsMultigraphGlobalRegionFlat.of_subset`, `multigraphInternalEdge_union_of_no_cross`,
`isMultigraphGlobalRegionFlat_union_iff`, `multigraphRegionConstraint_mul_eq_union`,
`place_multigraphCanonicalRegionRangeProjector_mul_eq_union`,
`multigraphCanonicalRegionRange_inf_eq_union`), and retired unused
`IsGIsometric.graphBondNetwork_torusIncidentFamily_ne_zero` (`RegularTwoByTwoNonzero.lean`).
