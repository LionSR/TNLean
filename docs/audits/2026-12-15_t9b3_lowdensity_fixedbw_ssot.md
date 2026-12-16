# Audit: Wave T-9b.3 — Collapse Fixed-Bandwidth Low-Density Stack onto Bandwidth-Uniform SSOT

**Date:** 2026-12-15
**Scope:** `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/{LowDensity,ImprovingFamily,DegenerateGround}/`

## Summary

Wave T-9b.3 retires the superseded fixed-bandwidth (`∀ η_LD > 0, ∃ C(η_LD)`) low-density
improving-family, viable-dimension, entropy, fixed-cut, single-vector, global MPS, and
orthonormal MPS basis stack onto the strictly stronger bandwidth-uniform (`∃ K > 0, ∀ η_LD > 0`)
stack in `UniformBandwidthLowDensityParameters.lean`, `UniformBandwidthLowDensity.lean`, and
`UniformBandwidthLowDensityApproximation.lean`.

## Deleted Lean Modules (9 files)

1. `LowDensity/LowDensityFilterParameters.lean` — fixed-bandwidth filter parameters; superseded by `UniformBandwidthLowDensityParameters.lean`.
2. `LowDensity/DyadicRegionalLowDensityWordFamily.lean` — live abstract word-viability theorem `exists_chebyshev_nested_word_viability_of_polynomial_family` relocated to `ImprovingFamily/ChebyshevNestedViability.lean`; fixed-bandwidth clauses superseded by `UniformBandwidthLowDensity.lean`.
3. `LowDensity/RegionalLowDensityFamily.lean` — superseded by `UniformBandwidthLowDensity.lean`.
4. `LowDensity/LongIntervalLowDensityFamily.lean` — superseded by `UniformBandwidthLowDensity.lean`.
5. `LowDensity/LowDensityMinimumDimension.lean` — superseded by `UniformBandwidthLowDensity.lean`.
6. `LowDensity/LowDensityEntropy.lean` — live degenerate-ground entropy theorems `dg_entropy_coefficient_bound` and `exists_physical_dg_interval_entropy_bound` relocated to `DegenerateGround/PhysicalDGViability.lean`; fixed-bandwidth low-density entropy superseded by `UniformBandwidthLowDensity.lean`.
7. `LowDensity/PhysicalLowDensitySharpApproximation.lean` — superseded by `UniformBandwidthLowDensityApproximation.lean`.
8. `LowDensity/PositiveDimensionLowDensityApproximation.lean` — superseded by `UniformBandwidthLowDensityApproximation.lean`.
9. `LowDensity/SharpRegionalLowDensityFamily.lean` — live budget-parameterized helpers `exists_nested_polynomial_with_recorded_gap` and `exists_sharp_regional_family_of_scalar_budgets` relocated to `ImprovingFamily/ChebyshevNestedViability.lean`; fixed-bandwidth wrapper superseded by `UniformBandwidthLowDensityApproximation.lean`.

## Trimmed Module

- `LowDensity/SharpApproximationParameters.lean` — excised dead fixed-bandwidth `Real.exists_sharp_low_density_scalar_parameters` (retaining all 5 universal/DG scalar lemmas).

## Deleted Blueprint Chapters (3 files)

- `blueprint/src/chapter/ch35_alvv_low_density_minimum.tex`
- `blueprint/src/chapter/ch35_alvv_low_density_log_dimension.tex`
- `blueprint/src/chapter/ch35_alvv_low_density_entropy.tex`

## Small-Module Ceiling Impact

- `MPS/AreaLaw` lowered `50 → 47` (`LowDensityFilterParameters` and `LowDensityMinimumDimension` deleted; `ChebyshevNestedViability` promoted from 2 to 5 public declarations).

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All live non-fixed-bandwidth declarations were
relocated with unchanged signatures and namespaces.
