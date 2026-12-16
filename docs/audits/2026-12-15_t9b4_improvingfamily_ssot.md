# Audit: Wave T-9b.4 — Collapse `ImprovingFamily` Legacy Hard-Clipped Stack & Intermediate Soft-LD Calibrations

**Date:** 2026-12-15
**Scope:** `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/`

## Summary

Wave T-9b.4 finishes the `MPS/AreaLaw/LowEnergyAlgorithm/` SSOT cleanup by
retiring the 4-file legacy hard-clipped low-energy improving family stack
(superseded by the soft-truncated fourth-order stack `FourthOrderSharpSoft*` /
`SoftLDTree*`) and the 4-file Generation 1–4 intermediate `EfficientSoftLowDensity*`
calibrations (superseded by Generation 5 `FourthOrderSharpSoftCalibration` +
`FourthOrderSharpSoftFamily` and Generation 6 `SoftLDTreeCalibration`), while
preserving the 4 live/reusable lemmas (`softWindowPerturbationLoss_le_of_band`,
`shrinkingBuffer`, `shrinkingBuffer_bounds`, and
`global_groundEnergy_error_of_five_region_soft_approximant`).

## Deleted Lean Modules (8 files, −4,706 gross LOC)

1. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/LowEnergyFilterParameters.lean` — legacy hard-clipped filter parameters (`Real.low_energy_*`); zero live callers.
2. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/PhysicalBufferedTargets.lean` — legacy hard-clipped five-region filter family (`exists_five_region_physical_low_energy_filter_family`); zero live callers; small module retired.
3. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/PhysicalLowEnergyFamily.lean` — legacy hard-clipped interval family (`exists_five_region_low_energy_family_on_larger_region`, `exists_physical_low_energy_interval_family`); zero live callers.
4. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/OriginalLowEnergyFamily.lean` — legacy hard-clipped original-window family (`exists_five_region_original_low_energy_filter_family`, `exists_interior_low_energy_original_filter_family`, `exists_physical_original_low_energy_interval_family`); zero live callers; small module retired.
5. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/EfficientSoftLowDensityUnboundedBand.lean` — Gen 2 single-parameter band calibration (`softBandScale`, `soft_residual_le_of_band`, `soft_low_density_calibrated_losses_of_band`, `calibrated_efficient_soft_low_density_family_of_threshold`, `exists_calibrated_efficient_soft_low_density_family_of_band`); relocated `softWindowPerturbationLoss_le_of_band` into `EfficientSoftLowDensityParameters.lean`.
6. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/EfficientSoftLowDensityShrinkingBuffer.lean` — Gen 3 quasi-polynomial shrinking-buffer calibration (`exists_shrinking_buffer_scale`, `exists_soft_family_quasipolynomial_bounds`, `exists_shrinking_buffer_efficient_soft_low_density_family`); relocated `shrinkingBuffer` and `shrinkingBuffer_bounds` into `EfficientSoftLowDensityParameters.lean`.
7. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/EfficientSoftLowDensitySharpParameters.lean` — Gen 4 logarithmic-order decoupled scalar calibration (`sharpSoft*`, `exists_sharp_soft_low_density_parameters`, `sharp_soft_low_density_losses`); strictly superseded by fourth-order `FourthOrderSharpSoftCalibration.lean` (`m = 4`).
8. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/EfficientSoftLowDensitySharpCalibration.lean` — Gen 4 logarithmic-order family (`exists_sharp_calibrated_efficient_soft_low_density_family`, `exists_sharp_shrinking_buffer_parameters`, `exists_sharp_shrinking_buffer_efficient_soft_low_density_family`); relocated `global_groundEnergy_error_of_five_region_soft_approximant` into `EfficientSoftLowDensityFamily.lean`, excising dead Gen 1 `exists_calibrated_efficient_soft_low_density_family` (fixed `η ≤ 34`, zero live callers).

## Deleted Blueprint File (1 file)

- `blueprint/src/chapter/ch35_interior_low_energy_parameters.tex` (0 surviving tags; `\input` removed from `ch35_gapped_chain_polynomial_filters.tex`).

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All live callers (`FourthOrderSharpSoftCalibration.lean`,
`FourthOrderSharpSoftFamily.lean`) were updated directly to import
`EfficientSoftLowDensityParameters` and `EfficientSoftLowDensityFamily`, and
`MPS/AreaLaw` small-module ceiling was ratcheted from `47` to `45`.
