# Wave PR-L2c Audit Note: Companion Migration for Rectangular `IsChannel` Unification

**Date:** 2026-12-15
**Companion QICLean PR:** `LionSR/QICLean#1540` (temporary pin `4f3f7b5817939f17425f8ae28d667b2a41d750e4`; re-pinned to `QICLean/main` squash-merge SHA once `#1540` merges)
**Policy reference:** `docs/project_conventions.md` (no-deprecation-alias rule)

## Summary

Migrates TNLean to QICLean's generalized rectangular `IsChannel` (`QICLean/Channel/Basic.lean`), replacing all references to the retired `IsKrausCPTP`, `IsKrausCPTP.isKrausCP` (→ `.cp`), `IsKrausCPTP.trace_map` (→ `.tp`), and `isKrausCPTP_of_isKrausCP_trace_preserving` (→ `IsChannel.mk` / `constructor`), updating the 3 direct destructuring/constructor sites (`AKLTOpenRecovery.lean`, `PureStateRFPEquivalence.lean`, `BNTAlgebraTensorClauseConditionalPhysicalMaps.lean`), and renaming all TNLean-owned `*_isKrausCPTP` declarations to `*_isChannel` without retaining `@[deprecated]` aliases.

## Renamed TNLean-Owned Public Declarations (`*_isKrausCPTP` → `*_isChannel`)

- **MPS/Examples:** `MPSTensor.projectorPetzRecovery_isChannel`, `MPOTensor.TwistedDimer.sigmaDimerRefine_isChannel`, `MPOTensor.TwistedDimer.sigmaDimerCoarse_isChannel`, `MPOTensor.TwistedDimer.refineMap_isChannel`, `MPOTensor.TwistedDimer.coarseMap_isChannel`, and example-local `refineMap_isChannel` / `coarseMap_isChannel` across `Dimer/`, `IdentityPlusZString/`, and `SpanningSectors/`
- **MPS/MPDO:** `UnitarySectorConjugacy.physicalT_isChannel`, `UnitarySectorConjugacy.physicalS_isChannel`, `oneSiteNormalizedAmbientSectorRestorationExtension_isChannel`, `twoSiteNormalizedAmbientSectorRestorationExtension_isChannel`, `normalizedVerticalSectorAmbientRestorationExtension_isChannel`, `MPOTensor.ExplicitEtaOperators.{normalizedEta_preparationMap,normalizedOmega_preparationMap,completedEta_preparationMap,completedOmega_preparationMap,completedEtaControlledMap,completedOmegaControlledMap,t0Map,t2Map,s0Map,s2Map,t0SectorMap,t2SectorMap,s0SectorMap,s2SectorMap}_isChannel`, `MPOTensor.blockAncillaryTraceMap_isChannel`, `MPOTensor.ancillaryTraceMap_isChannel`, `MPOTensor.refineFirstBlock_isChannel`, `MPOTensor.coarsenFirstBlock_isChannel`, `MPOTensor.refineFirstSite_isChannel`, `MPOTensor.coarsenFirstTwoSites_isChannel`, `refinementMapInChainCoordinates_isChannel`, `coarseningMapInChainCoordinates_isChannel`
- **MPS/Operator & MPS/RFP & MPS/Tensor:** `MPOTensor.PhysicalSectorFactorization.{t0Map,t2Map,s0Map,s2Map}_isChannel`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.{normalizedNeighboringPreparationMap,completedNeighboringPreparationMap,completedNeighboringControlledMap,completedThreeSitePreparationMap,completedThreeSiteControlledMap,physicalTMap,physicalSMap,physicalTSquaredMap,physicalSSquaredMap,localizedPhysicalTMap,localizedPhysicalSMap,t1Map,s1Map,tMap,sMap}_isChannel`, `sitewisePhysicalRecovery_isChannel`, `MPOTensor.residualPurificationChannel_isChannel`, `VaryingBondChain.siteTransferAt_isChannel`
- **PEPS:** `TNLean.PEPS.pepsBoundaryCoarseGraining_isChannel`, `TNLean.PEPS.pepsBoundaryRefinement_isChannel`

## Blueprint and Documentation Updates

- Updated 17 blueprint `.tex` files under `blueprint/src/chapter/` and `blueprint/qiclean_split_residual.json`.
- Updated `docs/glossary.md`, `docs/tactic_patterns.md`, `docs/formalization/degenerate-ground-projector-recovery.md`, and 5 paper-gap notes (`hjpw04_petz_factorization_maximally_mixed_scope.tex`, `cpsv16_ssa_equality_hayashi_markov.tex`, `psc21_adaptive_channel_round_scope.tex`, `cpgsv17_vertical_isometry_zero_sector.tex`, `cpsv16_peps_boundary_rfp_specification.tex`).
