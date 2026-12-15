# Audit: `PEPS/AreaLaw` CollarEntropy & Small-Module SSOT (`Wave T-10a2`)

- **Date:** 2026-12-15
- **Scope:** `TNLean/PEPS/AreaLaw/{Collar/Scales,Scanner/Histories,Scanner/Statuses,Polygons/SafeRectangles,CollarEntropy}/` and top-level `TNLean/PEPS/AreaLaw/`.
- **Motivation:** Retire 5 dead superseded stepping-stone modules, unify fixed-exponent vs.
  generic-exponent charge-energy copy-paste onto `GenericChargeEnergy.lean`, unify rough-selection
  and general-weight density selection onto `SourceRoughSelection.lean` + `SourceSelectedEnergy.lean`,
  and fold 13 small modules into their canonical owner modules, lowering the `PEPS/AreaLaw`
  small-module ceiling from `31` to `11`.

## Deleted Lean Modules (20 files)

### Group A: Dead Superseded Stepping-Stones (5 files)
1. `CollarEntropy/ChargePoints/SourceSelectedSharpDensity.lean` (`exists_sourceTarget_selected_actualCharge_sharp_density`) — weaker `n^(-ν)` intermediate superseded by `SourceSelectedSharpEnergy` (`n^(-8ν)`). Also excised its sole dead helper `exists_final_selectedDensity_le` from `SourceRoughBudgetPower.lean`.
2. `CollarEntropy/NormComparisons/SourceTargetSharpUpper.lean` (`exists_truncated_target_actualSharpUpper`) — superseded by `SourceTargetSharpMoments` + `ActualSharpComparison` + `SourceSelectedSharpComparison`.
3. `CollarEntropy/CollarInformation/PhysicalTemplateInformation.lean` (`exists_template_final_mutualInformation`) — superseded by `PhysicalCollarInformation.sublinearCollarBound_real`.
4. `CollarEntropy/BoxExponent/BootstrapRoundedClearance.lean` (`exists_two_mul_floor_rpow_ceil_mul_le`, `mul_collar_add_collar_le_of_two_mul_le`, `exists_bootstrap_collar_clearance`, `exists_regionEntropy_initial_rounded_collar_le_rpow`, `exists_regionEntropy_rounded_shell_le_uniform_rpow`) — superseded by `Polygons/SafeRectangles/RoundedClearance`, `RectangleBootstrapGeometry`, and `RectangleSourceEntropy`.
5. `Collar/Scales/RoundedScalePower.lean` (`floor_rpow_ceil_mul_rpow_le`, `rounded_shell_coefficient_uniform_le`) — sole importer was `BootstrapRoundedClearance`.

### Group B: Fixed-Exponent Charge-Energy Duplicates Unified onto `GenericChargeEnergy` (2 files)
6. `CollarEntropy/ChargePoints/ActualChargeEnergyCoefficients.lean` — verbatim specialization of `GenericChargeEnergy` to `finalSharpScannerExponents`. Relocated `CollarScan.actualChargeEntropyDefect_nonneg` and `actualChargeEnergyCoefficient` into `GenericChargeEnergy.lean`; retired fixed-exponent duplicates (`actualCharge_energy_of_badOldHistoryThreshold_le`, `exists_actualCharge_energy_threshold`, `finalActualChargeEnergyThreshold`, `actualCharge_energy_coefficients_of_threshold_le`, `exists_actualCharge_energy_coefficients`) and fixed-exponent `badOldHistoryThreshold` / `badOldHistory_of_badOldHistoryThreshold_le` / `exists_badOldHistory_threshold` in `BadOldHistoryDecay.lean`.
7. `CollarEntropy/ChargePoints/ActualSelectedChargeDensityEnergy.lean` — `actualCharge_defect_le_of_density_energy_bound` was a verbatim specialization of `GenericChargeEnergy.actualCharge_defect_le_of_density_energy_bound_at_exponent`; `eventually_exists_selected_actualCharge_sharp_comparison` had 0 Lean callers.

### Group C: Rough-Selection Unification & Small-Module Folds (13 files)
8–9. `NormComparisons/ActualTerminalCollarGeometry.lean` + `NormComparisons/ActualTerminalPrefixEntropy.lean` → folded into `NormComparisons/SourceActualTerminalEntropy.lean`.
10–12. `Collar/Scales/SharpComparisonSubtraction.lean` + `Collar/Scales/SharpSmallness.lean` + `NormComparisons/SuppliedTargetNormAttachment.lean` → folded into `NormComparisons/ActualSharpComparison.lean`.
13. `ChargePoints/SourceEndpointRoughBudget.lean` → folded into `ChargePoints/RoughSelectionBudget.lean`.
14–15. `Collar/Scales/SelectedEnergyDelta.lean` + `ChargePoints/SourceSelectedDensity.lean` → general-weight core `sourceTarget_selected_actualCharge_density_energy_explicit` factored into `ChargePoints/SourceRoughSelection.lean` (driving `sourceTarget_selected_actualCharge_rough_comparison_explicit` at `W = 4`, retiring `exists_sourceTarget_selected_actualCharge_density_energy`); `SelectedEnergyDelta` and `exists_sourceTarget_selected_actualCharge_source_density` folded into `ChargePoints/SourceSelectedEnergy.lean`.
16. `BoxExponent/BoxEntropySupremum.lean` → folded into `BoxExponent/PhysicalBoxBootstrap.lean`.
17. `Scanner/Statuses/PositivePrefixEntropyTransfer.lean` → collapsed onto `Budgets.abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le` and folded into `Scanner/Statuses/TargetTypicalWindow.lean`.
18. `BoundaryTheoremFromTwoFamilies.lean` → folded into `AreaLawExplicitConstant.lean`.
19. `FrustrationFreeAmplification.lean` → folded into `FrustrationFreeAreaLaw.lean`.
20. `Polygons/SafeRectangles/InitialBufferReal.lean` → folded into `SafeRectangleAreaLaw.lean`.

## Deleted Blueprint Files (5 `.tex` files)
- `blueprint/src/chapter/ch24_peps_area_law_source_selected_density.tex`
- `blueprint/src/chapter/ch24_peps_area_law_physical_template_information.tex`
- `blueprint/src/chapter/ch24_peps_bootstrap_rounded_clearance.tex`
- `blueprint/src/chapter/ch24_peps_initial_rounded_collar_entropy.tex`
- `blueprint/src/chapter/ch24_peps_uniform_rounded_shell_entropy.tex`

No deprecated compatibility aliases are retained, per `docs/project_conventions.md`.
