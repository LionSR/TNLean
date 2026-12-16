# Audit: Wave T-12a6 — `PeriodicSectorDecomposition` Delegation and `EquivalentBlocks`/`RepeatedBlocks` → `UnitGaugePhaseEquiv` SSOT

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/CanonicalForm/Periodic/CyclicSectors/PeriodicSectorDecomposition.lean`, `TNLean/MPS/Tensor/Defs.lean`, `TNLean/MPS/Transfer/Irreducible/Periodic.lean`, `TNLean/MPS/CanonicalForm/Periodic/Overlap/{GlobalGauge,NoSectorMatch,SectorMatchPropagation,Dichotomy}.lean`, `TNLean/MPS/FundamentalTheorem/Periodic/{RepeatedBlocks,EqualCaseCanonical,PhaseClasses}.lean`, `TNLean/MPS/FundamentalTheorem/SectorBNT/{UnblockedPeriodicExpansion,UnblockedPowerSumCoefficients}.lean`, `TNLean/MPS/FundamentalTheorem/Arbitrary/{Proportional,ClassWeights,WeightedStates}.lean`, `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/Sector/{PeriodicSectorRepresentatives,PeriodicBlockSeparation}.lean`, `blueprint/src/chapter/ch22_periodic_ft_overlap_{cyclic_sectors,sector_match_and_consequences}.tex`, `docs/paper-gaps/dccsp17_periodic_overlap_route_alignment.tex`

## Summary

1. **Cyclic-sector primitivity/irreducibility delegation (`PeriodicSectorDecomposition` → `CyclicSectorDecomposition`):**
   Deleted the reproved private corner-restriction and corner-bridge stack (`cornerRestriction_primitive_and_irreducible_of_cyclicDecomp`, `compressedSector_adjointTransferMap_cornerBridge_of_cyclicDecomp`, `adjointTransferMap_primitive_and_irreducible_sectorBlock_of_cyclicDecomp`) from `TNLean/MPS/CanonicalForm/Periodic/CyclicSectors/PeriodicSectorDecomposition.lean`, factored the shared adjoint peripheral-spectrum calculation (`peripheralEigenvalues_adjoint_eq_range_of_isPeriodic`), and delegated `primitive_and_irreducible_sectorBlocks_of_cyclicDecomp` directly to `CyclicSectorDecomposition.primitive_and_irreducible_sectorBlocks_of_cyclic_decomp_after_blocking` (deriving `∀ k, dim k ≠ 0` from the cyclic-projection sum and corner equivalences). All public declarations and signatures in `PeriodicSectorDecomposition.lean` are preserved identically.
2. **`EquivalentBlocks` / `RepeatedBlocks` unification onto `MPTensor.UnitGaugePhaseEquiv`:**
   - Added equivalence-relation and pure-gauge conversion API (`GaugeEquiv.toUnitGaugePhaseEquiv`, `UnitGaugePhaseEquiv.refl`, `UnitGaugePhaseEquiv.symm`, `UnitGaugePhaseEquiv.trans`) on the polymorphic SSOT predicate `MPTensor.UnitGaugePhaseEquiv` (`TNLean/MPS/Tensor/Defs.lean`), plus the norm-one phase bridges (`UnitGaugePhaseEquiv.of_norm_eq_one`, `UnitGaugePhaseEquiv.exists_norm_eq_one`) in `TNLean/MPS/Transfer/Irreducible/Periodic.lean`.
   - Retired `MPSTensor.EquivalentBlocks` (duplicate of `MPTensor.GaugeEquiv`, 0 external callers) and `MPSTensor.RepeatedBlocks` (same-dimension duplicate of `MPTensor.UnitGaugePhaseEquiv` with reversed orientation, mathematically equivalent with zero added hypotheses), and unified all 16 call-site modules and `MPSTensor.HetRepeatedBlocks` onto `MPTensor.UnitGaugePhaseEquiv`.
   - Kept `MPSTensor.HetRepeatedBlocks` as the genuine heterogeneous-dimension predicate (`∃ h : D₁ = D₂, UnitGaugePhaseEquiv (cast ... A) B`).
   - Replaced `IsPeriodic.period_eq_of_repeatedBlocks` (whose `_hRep` argument was unused) with `IsPeriodic.period_eq_of_peripheralEigenvalues_eq` matching `IsSpectrallyPeriodic.period_eq_of_peripheralEigenvalues_eq`.
   - Updated blueprint tags in `ch22_periodic_ft_overlap_cyclic_sectors.tex` and `ch22_periodic_ft_overlap_sector_match_and_consequences.tex`, and `\leanid{...}` in `docs/paper-gaps/dccsp17_periodic_overlap_route_alignment.tex`.

## Retired Duplicate Declarations (no `@[deprecated]` aliases)

Per TNLean's no-alias policy (`CLAUDE.md`, `docs/project_conventions.md`), the superseded duplicate predicates and wrappers were retired without deprecated aliases:

- `MPSTensor.EquivalentBlocks` → `MPTensor.GaugeEquiv`
- `MPSTensor.EquivalentBlocks.to_repeatedBlocks` → `MPTensor.GaugeEquiv.toUnitGaugePhaseEquiv`
- `MPSTensor.equivalentBlocks_iff_gaugeEquiv` → retired with `EquivalentBlocks`
- `MPSTensor.RepeatedBlocks` → `MPTensor.UnitGaugePhaseEquiv`
- `MPSTensor.RepeatedBlocks.symm` → `MPTensor.UnitGaugePhaseEquiv.symm`
- `MPSTensor.RepeatedBlocks.trans` → `MPTensor.UnitGaugePhaseEquiv.trans`
- `MPSTensor.RepeatedBlocks.reindexPhysical`, `MPSTensor.repeatedBlocks_reindexPhysical_iff` → retired (0 callers, 0 blueprint tags)
- `MPSTensor.repeatedBlocks_of_gaugePhaseData_norm_one` → `MPTensor.UnitGaugePhaseEquiv.symm` / `MPTensor.UnitGaugePhaseEquiv.of_norm_eq_one`
- `MPSTensor.IsPeriodic.period_eq_of_repeatedBlocks` → `MPSTensor.IsPeriodic.period_eq_of_peripheralEigenvalues_eq` (dropped unused `_hRep` hypothesis)
- `MPSTensor.repeatedBlocks_of_globalGauge` → `MPSTensor.exists_unitary_globalGauge` (0 Lean callers; stronger unitary witness directly tagged in blueprint)
- `MPSTensor.HetRepeatedBlocks.of_repeatedBlocks` → retired (0 external callers; `⟨rfl, h⟩` directly)
- `MPSTensor.RepeatedBlocks.peripheralEigenvalues_transferMap_eq` → `MPTensor.UnitGaugePhaseEquiv.peripheralEigenvalues_transferMap_eq`
- `MPSTensor.gaugePhaseEquiv_of_repeatedBlocks`, `MPSTensor.not_repeatedBlocks_of_not_gaugePhaseEquiv`, `MPSTensor.gaugePhaseEquiv_cast_symm_of_repeatedBlocks` → `MPTensor.UnitGaugePhaseEquiv.toGaugePhaseEquiv` / `.symm.toGaugePhaseEquiv`
- `MPSTensor.exists_ne_zero_isGaugeRelated_smul_of_repeatedBlocks_cast` → private helper `exists_ne_zero_isGaugeRelated_smul_of_unitGaugePhaseEquiv_cast` (0 external callers)
