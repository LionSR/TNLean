# Audit: Wave T-8b-2 — Collapse Untwisted `Regular*` Open-Region Stack onto Twisted SSOT

**Date:** 2026-12-15
**Scope:** `TNLean/PEPS/{Graph/Holonomy,Tensor/GraphState,Injectivity/Regular,Injectivity/Boundary}/`

## Summary

Wave T-8b-2 (Pillar 4 of Wave T-8b) retires the 6-file untwisted `Regular*`
open-region Gram, projector, coordinate, and cut-entropy stack onto the strictly
more general twisted SSOT stack, preserving every genuine untwisted theorem as
a short `u = 1` specialization while retiring pure untwisted duplicates.

## Deleted Lean Modules (6 files)

1. `TNLean/PEPS/Graph/Holonomy/RegularTwistedRegionConnectivity.lean` — merged into `RegularRegionConnectivity.lean`; retired untwisted `IsRegionLabelCompatible*` (6 decls; superseded by `IsTwistedRegionLabelCompatible*` at `u = w = 1`).
2. `TNLean/PEPS/Tensor/GraphState/RegularRegionGramExpansion.lean` — relocated general `tensorSiteGram`, `sum_star_regionIncidentWeight_mul`, `openRegionCoefficientMatrix_gram_apply`, `regularRegionIncidentConfigEquiv`, `regionIncidentBoundaryLabel_regular_iff` into `RegularOpenRegion.lean`; retired `regularOpenRegionMatrix_gram_apply{,_group}` (subsumed by `regularOpenRegionMatrix_crossGram_apply_group` at `a' = a`).
3. `TNLean/PEPS/Tensor/GraphState/RegularRegionGram.lean` — relocated `regularRegionGramScalar` into `RegularTwistedRegionGram.lean` and derived `regularOpenRegionMatrix_gram_of_connected` as a 15-line `u = w = 1, Δ = Γ` corollary of `regularTwistedOpenRegionMatrix_crossGram_of_connected`; retired `prod_regularSiteGram_eq_sum_compatible` and `sum_regularBoundary_translation_eq_card_mul_projector`.
4. `TNLean/PEPS/Injectivity/Regular/RegularProjectorOpenRegion.lean` — relocated the 7 site-level primitives (`RegionHalfEdgeConfig`, `regularSiteMap_regularLegProjector`, `isGIsometric_regularLegProjector`, `IsG{Injective,Isometric}.exists_regularProjectorCoefficients`, `IsGInjective.regularSiteMap_projector_coefficients`, `regionIncidentBoundaryLabel_regularGroup_iff`) and generalized `regionPhysicalProductMatrix_mul_regularTwistedOpenRegionMatrix` into `RegularProjectorTwistedRegion.lean`; retired `regularProjectorOpenRegionMatrix`, `regularProjectorOpenRegionMatrix_apply`, `regionPhysicalMap_eq_regularProjectorOpenRegionMatrix`, `regionPhysicalProductMatrix_mul_regularOpenRegionMatrix`, `regionPhysicalMap_regularProjectorOpenRegionMatrix`, `exists_regularProjectorOpenRegionMatrix`, and `regularProjectorTwistedRegionMatrix_one`.
5. `TNLean/PEPS/Injectivity/Regular/RegularRegionProjectorCoordinates.lean` — relocated `regularRegionCoordinates_rootLabels_of_tree_compatibility` and `regularProjectorOpenRegionMatrix_exists_normalized_ancilla` into `RegularTwistedRegionProjectorCoordinates.lean`, deriving `regularProjectorOpenRegionMatrix_coordinates` (stated for `regularProjectorTwistedRegionMatrix R (fun _ => 1)`) as a short corollary of `regularProjectorTwistedRegionMatrix_coordinates`.
6. `TNLean/PEPS/Injectivity/Boundary/RegularRegionEntropy.lean` — merged `regularRegionGramFactor{,_pos}`, `ofReal_regularRegionGramFactor`, `regularOpenComplementMatrix_eq_regularOpenRegionMatrix`, `regularPhysicalCutState`, `exists_positive_gram_regularOpenRegionMatrix_of_connected`, `regularOpenRegionMatrix_invariant`, `isGIsometric_regularOpenRegionMatrix_of_connected`, and `isGInjective_regularOpenRegionMatrix_of_connected` into `RegularTwistedRegionEntropy.lean`, deriving `exists_normalization_regularPhysicalCutState_of_connected` as a `S = Unit, u = 1, w = 1, Δ = Γ` corollary of `exists_normalization_regularTwistedPhysicalCutSuperposition`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All surviving callers were migrated directly to
`regularProjectorTwistedRegionMatrix R (fun _ => 1)` and the merged SSOT modules.
