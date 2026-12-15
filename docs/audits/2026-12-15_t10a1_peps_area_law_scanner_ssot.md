# Audit Note: Wave T-10a1 — PEPS Area-Law Conditional Scanner Dual Stack & Single-Round SSOT Retirement

**Date:** 2026-12-15
**Scope:** `TNLean/PEPS/AreaLaw/{Collar,Scanner,CollarEntropy}/`

## Summary
Retires the superseded abstract conditional scanner stack (`ScanData`, `ScanConstants`, `HistoryFacts`, `ScanTruncation`, `ScanInputs`, `ScanTransportInputs`, `scanner_estimate`, `scanner_estimate_actualScan`) and single-round stepping-stone wrappers in favor of the unconditional physical Proposition 9.2 stack (`SourceScanner.scannerStatement`, `ActualRoundTransport.actualRounds_transport_planeDomainGraph`, `ActualChargeEntropySum.actualCharges_integral_bound_planeDomainGraph`, `ActualSelectedChargeEnergy`).

Per `docs/project_conventions.md`, no `@[deprecated]` aliases are retained for retired declarations.

## Retired Modules (13 files deleted)
1. `TNLean/PEPS/AreaLaw/CollarEntropy/CollarInformation/PhysicalScanner.lean`
2. `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/Scanner.lean`
3. `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/EntropyBalance.lean`
4. `TNLean/PEPS/AreaLaw/Scanner/Rounds/ActualScanTransportInputs.lean`
5. `TNLean/PEPS/AreaLaw/Scanner/Rounds/ActualHistoryFacts.lean`
6. `TNLean/PEPS/AreaLaw/Scanner/Statuses/ScanTruncationInputs.lean`
7. `TNLean/PEPS/AreaLaw/Scanner/Rounds/ActualRoundParameterIntegral.lean`
8. `TNLean/PEPS/AreaLaw/Scanner/Rounds/TransportRoundParameterIntegral.lean`
9. `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/ActualChargeParameterBound.lean`
10. `TNLean/PEPS/AreaLaw/Scanner/Rounds/ActualTransportEstimates.lean`
11. `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/ActualChargeEnergyBound.lean`
12. `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/Selection.lean`
13. `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/ActualChargeSelectionBound.lean`

## Relocated Live Declarations (Zero Callers Broken)
- `CollarScan.target`, `CollarScan.shell` → `TNLean/PEPS/AreaLaw/Scanner/Statuses/PrefixBoundary.lean`
- `CollarScan.actualScanRound`, `CollarScan.actualScanRound_of_charge` → `TNLean/PEPS/AreaLaw/Scanner/Rounds/ActualScanMeasures.lean`
- `CollarScan.actualCharge_energyError_le_planeDomainGraph` → `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/EnergyBalance.lean`
- `exists_mem_Icc_le_of_sum_integral_le`, `CollarScan.exists_actualCharge_point_of_sum_integral_le`, `CollarScan.actualCharges_selection_planeDomainGraph_of_finiteFamilyTransportBound`, `CollarScan.actualCharges_selection_planeDomainGraph` → `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/ActualSelectedChargeEnergy.lean`

## Trimmed Declarations
- `TNLean/PEPS/AreaLaw/Collar/Defs.lean`: removed `ScanConstants`, `HistoryFacts`, `ScanTruncation`, `ScanInputs`, `ScanData`, `ScanData.terminalBound`, `ScanData.defectEnergy`, `ScanData.IntegratedChargeBound`.
- `TNLean/PEPS/AreaLaw/Collar/Scales/Budgets.lean`: removed `ScanConstants.truncationThreshold`, `ScanData.log_q_nonneg`, `ScanData.SXt_le*`, `ScanData.SQt_le*`, `ScanData.terminalBound_le_of`, `ScanConstants.budgetConstant`, `budgetThreshold`, `budgets_of_budgetThreshold_le`, `exists_budgets`.
- `TNLean/PEPS/AreaLaw/CollarEntropy/ChargePoints/EnergyBalance.lean`: removed `ScanData.goodOld_le`, `ScanData.energySum_le`, `exists_defectEnergy_le`.

## Small-Module Ceiling Impact
`PEPS/AreaLaw` small modules lowered from **38 → 31** (`-7`).
