# Audit: Wave T-12b4 — Collapse CZX Rectangle & Wrapping-Rectangle Stacks onto `SimpleDualBoundary` SSOT

**Date:** 2026-12-16
**Scope:** `TNLean/PEPS/Examples/CZX/` and `TNLean/PEPS/Examples/CZXRectangleBoundary.lean`

## Summary

Wave T-12b4 collapses the legacy bounded-rectangle and wrapping-rectangle CZX PEPS
boundary stacks onto the general `SimpleDualBoundary` single source of truth
(`CZXSimpleRegionBoundary.lean`, `CZXSimpleRegionSupport.lean`,
`CZXSimpleRegionDensity.lean`).

Specifically:

1. **General complement lemmas relocated:** `openRegionWeight_czxPlaquetteComplement`
   and `stateCoeff_czxPlaquetteComplement` moved from `CZXRectangleDensity.lean` into
   `CZXOpenRegion.lean` so `CZXSimpleRegionDensity.lean` and
   `CZXArbitraryRegionDensity.lean` depend on them directly without importing any
   rectangle module.
2. **1D abstract boundary chain consolidated:** the three region-independent 1D chain
   MPU identifications (`onSiteOperator_czxLegOperator_mul_czxBoundaryEmbedding`,
   `czxBoundaryEmbedding_conjTranspose_mul_onSiteOperator_mul`,
   `onSiteOperator_czxLegOperator_mul_czxBoundaryEmbedding_review`) moved from
   `CZXSymmetry.lean` into `CZXBoundaryChain.lean`.
3. **1D boundary anomaly decoupled:** `CZXBoundaryAnomaly.lean` no longer imports
   `CZXWrappingRectangle.lean`; it holds the pure 1D two-site-blocked `ℤ₂` family
   `czxBoundaryFamily` and its nontrivial `H³(ℤ₂, ℂˣ)` anomaly class.
4. **`SimpleDualBoundary` transport & rectangle specializations:**
   - `SimpleDualBoundary.congr` and `SimpleDualBoundary.translate` added to
     `CZXSimpleRegionBoundary.lean`.
   - `czxRectangleSimpleDualBoundary` (bounded coordinate rectangles) and
     `czxWrappingRectangleSimpleDualBoundary` (cyclic coordinate rectangles via torus
     translation from the origin rectangle) constructed atop
     `TNLean/PEPS/Examples/CZXRectangleBoundary.lean`.
   - All mathematically distinct bounded-rectangle and wrapping-rectangle support,
     dimension, reduced-density support/rank/trace-normalization, printed CZX MPO,
     and two-site-blocked anomalous `ℤ₂` boundary corollaries are derived as short
     specializations of `SimpleDualBoundary.*`.

## Deleted Lean Modules (6 files, −1,644 gross LOC)

1. `TNLean/PEPS/Examples/CZX/CZXRectangleSupport.lean` (357 LOC) — rectangle-only
   plaquette constraint proof; superseded by
   `SimpleDualBoundary.boundaryLabels_mem_range_of_openRegionWeight_ne_zero`.
2. `TNLean/PEPS/Examples/CZX/CZXRectangleMap.lean` (323 LOC) — rectangle-only
   effective boundary coordinates, selectors, injectivity, range/dimension, and
   monomial symmetry intertwiner; superseded by `SimpleDualBoundary.*` in
   `CZXSimpleRegionSupport.lean`.
3. `TNLean/PEPS/Examples/CZX/CZXRectangleDensity.lean` (188 LOC) — rectangle-only
   reduced-density support/rank/normalization (2 general complement lemmas relocated
   to `CZXOpenRegion.lean`); superseded by `SimpleDualBoundary.*` in
   `CZXSimpleRegionDensity.lean`.
4. `TNLean/PEPS/Examples/CZX/CZXSymmetry.lean` (216 LOC) — 3 abstract 1D boundary-chain
   MPU theorems relocated to `CZXBoundaryChain.lean`; rectangle printed-MPO theorem
   superseded by `SimpleDualBoundary.regionPhysicalProductMatrix_boundaryMatrix_review`.
5. `TNLean/PEPS/Examples/CZX/CZXWrappingRectangleTransport.lean` (220 LOC) — custom
   open-region contraction translation; superseded by `SimpleDualBoundary.translate`.
6. `TNLean/PEPS/Examples/CZX/CZXWrappingRectangle.lean` (340 LOC) — translated
   rectangle boundary map, symmetry, and reduced-density proofs; superseded by
   `czxWrappingRectangleSimpleDualBoundary` specializing `SimpleDualBoundary.*`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead
declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All live callers, blueprint chapters
(`ch24_peps_czx_rectangle_boundary.tex`, `ch24_peps_czx_wrapping_rectangle.tex`,
`ch24_peps_czx_boundary_anomaly.tex`, CZX section of `ch24_peps_torus_examples.tex`),
glossary entries (`docs/glossary.md`), and paper-gap citations
(`docs/paper-gaps/rmp_peps_czx_boundary_chain.tex`) were updated directly.
