# Audit: Wave T-12b1 — Retire Superseded 2-Step & Origin-Only PEPS Flux Prototypes and Unify Gauged Route Steps

**Date:** 2026-12-16
**Scope:** `TNLean/PEPS/Injectivity/Flux/` and `TNLean/PEPS/Injectivity/FluxString/`

## Summary

Wave T-12b1 removes 13 superseded 2-step and origin-only flux-movement prototype
modules (2,556 gross LOC, zero external callers anywhere in `TNLean/`) that were
replaced by the arbitrary-position, arbitrary-length four-direction route stack
(`TorusTranslatedFluxMove.lean`, `TorusVerticalFluxMove.lean`,
`TorusActualRouteFluxMove.lean`, `TorusSweptRouteBondAssignments.lean`,
`TorusSweptPhysicalRouteComposition.lean`,
`TorusSweptRouteJointFluxMeasurement.lean`,
`TorusSweptPhysicalRouteMeasurement.lean`). It also unifies the two duplicated
horizontal/vertical common-background gauged move modules
(`TorusGaugedHorizontalFluxMove.lean` and `TorusGaugedVerticalFluxMove.lean`,
295 gross LOC) directly into `TorusGaugedRouteStep.lean` via a shared
two-chord gauged-move core parameterized by `horizontal : Bool`, keeping
`RegularConnectorHolonomy.lean` and `TorusActualPlaquetteVacancy.lean` live.

## Deleted Lean Modules (15 files, −2,851 gross LOC)

### Superseded 2-Step Swept-String Prototypes (`PEPS/Injectivity/FluxString/`, 8 files)

1. `TNLean/PEPS/Injectivity/FluxString/TorusSweptStringEndpointHolonomy.lean` — origin-patch endpoint holonomy prototype (`regularWalkHolonomy_torusSweptStringInitial`, `torusSweptPatchEndpoint_mem_sweptStringVertices`, `regularWalkHolonomy_torusSweptStringOperators`); zero live callers.
2. `TNLean/PEPS/Injectivity/FluxString/TorusSweptPatchConnectorTransport.lean` — origin-patch connector and B-joint loop holonomy prototype (`torusSweptPatchBJointLoop`, `regularWalkHolonomy_torusSweptString*_connector*`, `regularWalkHolonomy_torusSweptString*_BJointLoop`); zero live callers.
3. `TNLean/PEPS/Injectivity/FluxString/TorusSweptHorizontalStep.lean` — single-step rightward swept-string prototype (`torusSweptStringRightStepOperators*`, `regularWalkHolonomy_torusSweptStringRightStep`); zero live callers.
4. `TNLean/PEPS/Injectivity/FluxString/TorusInitialStringRightPhysicalStep.lean` — physical step for the initial rightward move (`torusFirstRightStepGauge`, `IsGIsometric.exists_unitary_torusInitialStringRightPhysicalStep`); zero live callers.
5. `TNLean/PEPS/Injectivity/FluxString/TorusInitialStringPhysicalCrossing.lean` — first string-crossing prototype (`torusFirstStringCrossing*`, `IsGIsometric.exists_unitary_torusFirstStringCrossing`); zero live callers.
6. `TNLean/PEPS/Injectivity/FluxString/TorusSecondStringPhysicalCrossing.lean` — second string-crossing prototype (`torusSecondStringCrossing*`, `IsGIsometric.exists_unitary_torusSecondStringCrossing`); zero live callers.
7. `TNLean/PEPS/Injectivity/FluxString/TorusTwoStepStringPhysicalRoute.lean` — two-step composite physical route prototype (`torusSweptStringRightStep_extension_initial`, `IsGIsometric.exists_unitary_torusTwoStepStringRoute`); zero live callers.
8. `TNLean/PEPS/Injectivity/FluxString/TorusTwoStepStringRouteHolonomy.lean` — two-step route holonomy readout (`torusTwoStepStringPlaquette`, `torusSecondStringCrossingOutput_*`, `regularWalkHolonomy_torusTwoStepString_*`); zero live callers.

### Superseded Origin-Only & Single-Axis Flux Prototypes (`PEPS/Injectivity/Flux/`, 5 files)

9. `TNLean/PEPS/Injectivity/Flux/TorusTwoPlaquetteFluxHolonomy.lean` — origin-only `(0,0)` two-plaquette flux holonomy (`torusTwoPlaquetteFluxAssignment*`, `regularWalkHolonomy_twoPlaquetteTreeCycleAssignment`), superseded by arbitrary-position `TorusTranslatedFluxMove.lean`; zero live callers.
10. `TNLean/PEPS/Injectivity/Flux/TorusTwoPlaquettePhysicalFluxMove.lean` — origin-only open two-plaquette move (`IsGIsometric.exists_unitary_torusTwoPlaquettePhysicalFluxMove`), superseded by `TorusTranslatedFluxMove.lean`; zero live callers.
11. `TNLean/PEPS/Injectivity/Flux/TorusTwoPlaquetteGlobalFluxMove.lean` — origin-only global two-plaquette move (`IsGIsometric.exists_unitary_torusTwoPlaquetteGlobalFluxMove`), superseded by `TorusTranslatedFluxMove.lean`; zero live callers.
12. `TNLean/PEPS/Injectivity/Flux/TorusActualHorizontalFluxMove.lean` — horizontal-only actual flux move (`torusActualHorizontalFluxMove*`, `IsGIsometric.exists_unitary_torusActualHorizontalFluxMove`), superseded by four-direction `TorusActualRouteFluxMove.lean`; zero live callers.
13. `TNLean/PEPS/Injectivity/Flux/TwoPlaquetteTransportTable.lean` — auxiliary two-plaquette edge-transport comparison table (`twoPlaquette_internal_eq_of_edgeTransports`, `verticalTwoPlaquette_internal_eq_of_transports`, `translatedTwoPlaquette_internal_eq_of_transports`, `torusVerticalFluxAssignment_up_transport`, `torusVerticalFluxAssignment_right_transport_of_ne`), used only by the retired 2-step crossing prototypes; zero live callers.

### Unified Horizontal/Vertical Gauged Flux Moves (`PEPS/Injectivity/Flux/`, 2 files)

14. `TNLean/PEPS/Injectivity/Flux/TorusGaugedHorizontalFluxMove.lean` — horizontal common-background gauged move (`torusGaugedHorizontalFluxAssignment*`, `IsGIsometric.exists_unitary_torusGaugedHorizontalFluxMove`), unified into `TorusGaugedRouteStep.lean` (`horizontal := true`).
15. `TNLean/PEPS/Injectivity/Flux/TorusGaugedVerticalFluxMove.lean` — vertical common-background gauged move (`torusGaugedVerticalFluxAssignment*`, `IsGIsometric.exists_unitary_torusGaugedVerticalFluxMove`), unified into `TorusGaugedRouteStep.lean` (`horizontal := false`).

## Blueprint Updates

- Deleted 13 dead auxiliary `blueprint/src/chapter/ch24_peps_*.tex` subchapters with zero surviving Lean tags and removed their `\input` lines from `blueprint/src/chapter/ch24_peps_anyons_fluxes.tex`.
- Trimmed the retired `thm:peps_actual_horizontal_flux_operation` lemma from `blueprint/src/chapter/ch24_peps_actual_horizontal_flux_move.tex`, retaining `thm:peps_actual_horizontal_vacancy` for live `TorusActualPlaquetteVacancy.lean`.
- Updated `blueprint/src/chapter/ch24_peps_gauged_route_step.tex` to tag `TNLean.PEPS.torusRouteStepAssignment_one` and cite the unified underlying lemmas directly.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All 13 retired prototype modules had zero live
callers in `TNLean/`, and the sole live consumer of the horizontal/vertical
gauged move modules (`TorusGaugedRouteStep.lean`) now implements both axes
through a single unified two-chord core.
