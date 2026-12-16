# Audit: Wave T-10c1 — Retire Unreachable `BirthRegions` Connected-Components Branch & Fold All 8 Small Modules

**Date:** 2026-12-15
**Scope:** `TNLean/PEPS/AreaLaw/BirthRegions/`

## Summary

Wave T-10c1 removes the 5-file unreachable topological connected-components
proof detour (`−1,229` LOC, 17 dead declarations, 2 small modules) that was
superseded when `Stars/InitialStars.lean` formalized Lemma 11.3
(`geometry:initial-stars`) directly via `IsIsolatedStar` + `InitialActiveRays`
+ `InitialSectorAssignment`, and folds all 8 remaining live small modules in
`BirthRegions/` into cohesive layer-respecting target modules (preserving all
fully-qualified declaration names verbatim), ratcheting `PEPS/AreaLaw`'s
small-module ceiling from **11 → 1**.

## Deleted Superseded Proof-Detour Modules (5 Lean + 5 `.tex`, −1,229 Lean LOC)

1. `TNLean/PEPS/AreaLaw/BirthRegions/Fans/FanRadialConvexity.lean` — local auxiliary inside `geometry:initial-stars` proof lines 352–363; 0 live callers.
2. `TNLean/PEPS/AreaLaw/BirthRegions/Fans/FanRadialPieces.lean` — local auxiliary inside proof lines 352–370; 0 live callers.
3. `TNLean/PEPS/AreaLaw/BirthRegions/Fans/FanInactiveSeams.lean` — local auxiliary inside proof lines 352–370; 0 live callers.
4. `TNLean/PEPS/AreaLaw/BirthRegions/Fans/FanRunConnectedness.lean` — local auxiliary inside proof lines 352–370; 0 live callers.
5. `TNLean/PEPS/AreaLaw/BirthRegions/InitialRegions/InitialSectorComponents.lean` — root of the unreachable connected-components branch; 0 importers outside barrel aggregator.

Deleted companion blueprint files: `ch24_peps_area_law_{inactive_fan_seams,connected_fan_runs,closed_half_fan,fan_components,initial_sector_components}.tex`, plus dead blocks trimmed from `ch24_peps_area_law_{cell_fan_radial_cuts,fan_pieces}.tex`.

## Folded Small Modules (7 files folded; all declaration names preserved verbatim)

1. `Fans/DummyCorners.lean` → `Fans/SideSubdivisionMask.lean`
2. `Fans/FanSideContacts.lean` → `Fans/ElementarySideReciprocity.lean`
3. `Fans/FanFrontiers.lean` → `Fans/FanRunContacts.lean` *(eliminates 2 small modules at once)*
4. `InitialRegions/PrimaryFineCellCover.lean` → `Layers/NonbeltPrimaries.lean`
5. `InitialRegions/InitialStarFrontiers.lean` → `InitialRegions/InitialRegionBoundaries.lean`
6. `Stars/RepairInductionStatement.lean` → `Stars/RepairInduction.lean`
7. `FinalRegions/RepairFinalRegion.lean` → `FinalRegions/RepairStabilization.lean`

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All folded declarations retain their exact
fully-qualified `TNLean.PEPS.AreaLaw.Geometry.*` names; all 17 retired
declarations belonged exclusively to the unreachable connected-components branch.
