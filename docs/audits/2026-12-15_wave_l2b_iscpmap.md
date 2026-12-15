# Companion PR-L2b: Migrate TNLean from `IsKrausCP` to rectangular `IsCPMap`

**Date:** 2026-12-15  
**Scope:** Coordinated companion to QICLean Wave PR-L2b (`IsCPMap` ← `IsKrausCP`), bumping the `qiclean` dependency pin and migrating all TNLean callers and TNLean-owned `*_isKrausCP` declarations without deprecated aliases (per `docs/project_conventions.md`).

## Summary

QICLean Wave PR-L2b generalizes `IsCPMap` in `QICLean/Channel/Basic.lean` to arbitrary finite rectangular maps `{m n : Type*} [Fintype n]` and retires `IsKrausCP`, `isKrausCP_iff_isCPMap`, `isKrausCP_comp` (in favor of outer-first `IsCPMap.comp`), and duplicate rectangular wrappers. This companion PR migrates all 20 TNLean `.lean` files, 4 blueprint `.tex` files, and 1 paper-gap note.

`IsKrausCPTP`, `IsKrausCPTP.isKrausCP`, and `isKrausCPTP_of_isKrausCP_trace_preserving` remain until the immediately following Wave PR-L2c (`IsChannel` ← `IsKrausCPTP`).

## Renamed TNLean-owned public declarations

| Former declaration | Canonical replacement |
|---|---|
| `MPOTensor.transportTToVerticalCoordinates_isKrausCP` | `MPOTensor.transportTToVerticalCoordinates_isCPMap` |
| `MPOTensor.transportSToVerticalCoordinates_isKrausCP` | `MPOTensor.transportSToVerticalCoordinates_isCPMap` |
| `MPOTensor.verticalSectorAmbientRetractionExtension_isKrausCP` | `MPOTensor.verticalSectorAmbientRetractionExtension_isCPMap` |
| `MPOTensor.normalizedVerticalSectorAmbientRestorationExtension_isKrausCP` | `MPOTensor.normalizedVerticalSectorAmbientRestorationExtension_isCPMap` |
| `MPOTensor.BNTAlgebraTensorClause.oneSiteAmbientSectorRetractionExtension_isKrausCP` | `MPOTensor.BNTAlgebraTensorClause.oneSiteAmbientSectorRetractionExtension_isCPMap` |
| `MPOTensor.BNTAlgebraTensorClause.oneSiteNormalizedAmbientSectorRestorationExtension_isKrausCP` | `MPOTensor.BNTAlgebraTensorClause.oneSiteNormalizedAmbientSectorRestorationExtension_isCPMap` |
| `MPOTensor.BNTAlgebraTensorClause.twoSiteAmbientSectorRetractionExtension_isKrausCP` | `MPOTensor.BNTAlgebraTensorClause.twoSiteAmbientSectorRetractionExtension_isCPMap` |
| `MPOTensor.BNTAlgebraTensorClause.twoSiteNormalizedAmbientSectorRestorationExtension_isKrausCP` | `MPOTensor.BNTAlgebraTensorClause.twoSiteNormalizedAmbientSectorRestorationExtension_isCPMap` |
| `MPOTensor.BNTAlgebraTensorClause.UnitarySectorConjugacy.rawPhysicalT_isKrausCP` | `MPOTensor.BNTAlgebraTensorClause.UnitarySectorConjugacy.rawPhysicalT_isCPMap` |
| `MPOTensor.BNTAlgebraTensorClause.UnitarySectorConjugacy.rawPhysicalS_isKrausCP` | `MPOTensor.BNTAlgebraTensorClause.UnitarySectorConjugacy.rawPhysicalS_isCPMap` |

*(Private lemma `ambientRefineActive_isKrausCP` in `CaseIIAbsorptionCounterexample.lean` is likewise renamed to `ambientRefineActive_isCPMap`.)*

## Migrated QICLean imports/references

- `IsKrausCP` → `IsCPMap`
- `isKrausCP_comp hT hS` → `hS.comp hT` / `IsCPMap.comp hS hT` (across 6 TNLean files)
- `singleKrausMap_isKrausCP`, `Matrix.rectangularKrausMap_isKrausCP`, `Matrix.tracePrepareMap_isKrausCP`, `Matrix.supportComplementMap_isKrausCP`, `Matrix.supportCompletion_isKrausCP`, `Matrix.partialTraceRightPetzMap_isKrausCP`, `isKrausCP_sum_comp_singleKrausMap`, `Matrix.isKrausCP_sub_smul_tracePrepareMap_of_choi_domination`, `ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef` → corresponding `*_isCPMap*` names.
