# Wave T-11a Audit Note: `MPS/MPDO` SSOT Unification and Small-Module Folds

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/MPDO/`
**Policy reference:** `docs/project_conventions.md` (no-deprecation-alias rule)

## Summary

Retires three duplicate SSOT definitions in `TNLean/MPS/MPDO/` onto their canonical definitions without retaining `@[deprecated]` aliases, and folds 12 small modules (`≤ 2` top-level public declarations) into their owning modules, lowering the `MPS/MPDO` small-module count from `13` to `1` (retaining `CyclicActiveSector/CyclicActiveCutRegrouping.lean`, 835 LOC).

## Retired Public Declarations (SSOT-1 & SSOT-2)

1. **`MPOTensor.BNTAlgebraTensorClause.TwoSiteExactSectorGauge.RelabeledTwoSiteSectorAlgebra`**
   - Removed from `TNLean/MPS/MPDO/AmbientSectorMaps/BNTAlgebraTensorClauseDirectSumUnitary.lean`.
   - Replaced by the canonical `MPOTensor.BNTAlgebraTensorClause.TwoSiteMultiplicitySpectrum.RelabeledTwoSiteSectorAlgebra` (`TNLean/MPS/MPDO/AmbientSectorMaps/BNTAlgebraTensorClauseAmbientSectorCoordinates.lean`), accessed via `S.toTwoSiteMultiplicitySpectrum.RelabeledTwoSiteSectorAlgebra`.
   - Blueprint updated in `blueprint/src/chapter/ch21_mpdo_rfp_bnt_direct_sum_unitary_conjugations.tex`.
2. **`MPOTensor.ExplicitEtaOperators.RankOneTraceFactorization`**
   - Removed from `TNLean/MPS/MPDO/PhysicalSector/EtaPreparation.lean`.
   - Replaced by the canonical `Matrix.EtaRankOneTraceFactorization` (`TNLean/MPS/MPDO/CommutingForm/CommutingBondEtaBoundaryTrace.lean`), whose imports were lowered to `QICLean.Algebra.PartialTrace` and `TNLean.MPS.Operator.PhysicalSector.CommutingBondEtaCyclicCore`.
   - Blueprint unified in `blueprint/src/chapter/ch21_mpdo_rfp_simple_local_normalized_preparations_completed_channels.tex` and `blueprint/src/chapter/ch21_mpdo_rfp_commuting_form_cyclic_active_markov.tex` (deleting the duplicate `def:mpdo_generic_eta_rank_one_trace_factorization`).
3. **`MPOTensor.ExplicitEtaOperators.EtaIndex`**
   - Removed from `TNLean/MPS/MPDO/PhysicalSector/EtaPreparation.lean`.
   - Replaced by the canonical `Matrix.EtaEdgeIndex hη.dL hη.dR` (`TNLean/MPS/Operator/PhysicalSector/CommutingBondEtaCyclicCore.lean`).

## Small-Module Folds (`13 → 1`)

All moved public declarations preserve their exact names, namespaces, and types:

| Deleted Small Module (`TNLean.MPS.MPDO.*`) | Target Module (`TNLean.MPS.MPDO.*`) |
|---|---|
| `CPSVBNTTheoremEquivalence` | `AmbientSectorMaps.BNTAlgebraTensorClauseReflectedTarget` |
| `CyclicActiveSector.CyclicActiveTraceProductIdentities` | `CyclicActiveSector.CyclicActiveRetainedCoordinates` |
| `Entropy.SALTraceTransfer` | `Entropy.SourceZCLMarginal` |
| `MPOAction.OperatorClosurePowerSum` | `Coefficients.LengthIndependentCoefficients` |
| `PhysicalSector.PhysicalSectorPhysicalTransport` | `BNTSectors.BNTFactorizationChannels` |
| `PhysicalSector.SALPhysicalSectorCyclicPositivity` | `PhysicalSector.InverseMapActiveSectorPrimitivity` |
| `PhysicalSector.SectorChainFiberContraction` | `CyclicActiveSector.CyclicActiveFourthRegionContraction` |
| `Purification.PureStateRFPEquivalence` | `Purification.PureRFPSAL` |
| `SectorMaps.BNTAlgebraTensorClausePositivity` | `Coefficients.BNTAlgebraTensorClause` |
| `SectorMaps.VerticalSectorDensityBlocks` | `SectorMaps.VerticalSectorIdentity` |
| `Vertical.HorizontalBlocking` | `Vertical.VerticalCanonicalForm` |
| `Vertical.VerticalBNTConstruction` | `Vertical.VerticalCanonicalForm` |

## Documentation, Aggregators, and Ceilings

- Updated 10 non-target caller imports, 3 paper-gap notes (`cpsv16_vertical_sector_invertibility.tex`, `cpgsv17_vertical_cf_grouping.tex`, `cpgsv17_vertical_diagonal_restriction.tex`), `docs/paper-gaps/README.md`, and `docs/library_layers.md`.
- Regenerated import aggregators via `python3 scripts/generate_import_aggregators.py`.
- Lowered `MPS/MPDO` in `scripts/small_lean_module_ceilings.txt` from `13` to `1`.
