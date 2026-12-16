# Audit: Wave T-12b8 — Retire Superseded PEPS Union Wrapper & 6×4 Honeycomb Stepping-Stone

**Date:** 2026-12-16
**Scope:** `TNLean/PEPS/{FundamentalTheorem/Normal,Graph/Region,Examples/Cluster}/`

## Summary

Wave T-12b8 (P8 of Wave T-12b) deletes two self-contained superseded PEPS branches with zero
external callers outside generated import aggregators, eliminating ~930 LOC of redundant Lean
scaffolding while keeping the surviving general SSOT implementations intact:

1. **Superseded abstract union contraction-chain wrapper:** `OverlapUnion.lean` already proves
   `regionBlockedTensorInjective_union_overlap` (and `UnionInjectivity.lean` proves
   `regionBlockedTensorInjective_union`) directly from the four-region fiber decomposition.
   `InjectiveRegionContraction.lean` and `InjectiveRegionUnion.lean` only repackaged the same
   proof through two unused wrapper structures (`InjectiveUnionContractionMaps`,
   `InjectiveUnionContractionChain`).
2. **Concrete `6 × 4` honeycomb torus stepping-stone:** `HoneycombHexFace.lean`,
   `HoneycombPlaquettePartition.lean`, and `HoneycombBlockedPEPS.lean` already prove graph-generic
   hexagonal-face injectivity, the full torus-dimension characterization (`6 ∣ width, 2 ∣ height`),
   general parity-aligned brick injectivity, and the Fundamental Theorem for the plaquette-blocked
   honeycomb PEPS. `HoneycombFacePartition.lean` only verified the single `6 × 4` torus by finite
   enumeration (`decide`).

## Deleted Lean Modules (3 files)

1. `TNLean/PEPS/FundamentalTheorem/Normal/InjectiveRegionUnion.lean` (444L) — retired
   `unionContraction2`, `unionContraction12`, `injectiveUnionContractionMaps`,
   `injectiveUnionContractionChain`, `regionBlockedTensorMap_union_ker_eq_bot`, and
   `injectiveRegion_union` (all superseded by `regionBlockedTensorInjective_union_overlap` in
   `TNLean/PEPS/Injectivity/Region/OverlapUnion.lean`).
2. `TNLean/PEPS/Graph/Region/InjectiveRegionContraction.lean` (107L) — retired
   `InjectiveUnionContractionMaps`, `InjectiveUnionContractionChain`,
   `InjectiveUnionContractionChain.union_contraction_ker_eq_bot`, and
   `InjectiveUnionContractionChain.union_contraction_injective` (sole caller was
   `InjectiveRegionUnion.lean`).
3. `TNLean/PEPS/Examples/Cluster/HoneycombFacePartition.lean` (382L) — retired the concrete
   `6 × 4` finite-enumeration check (`hadamardEntry_columnGram`, `HoneycombFace.{Bits,Role,offset,
   shift,cellSite,cellPartition,translatedIncidence}`, and `HoneycombFace.Cell.*`; superseded by
   `HoneycombHexFace.lean`, `HoneycombPlaquettePartition.lean`, and `HoneycombBlockedPEPS.lean`).

## Blueprint & Documentation Updates

- Consolidated `lem:peps_injectiveRegion_union` into `lem:peps_injectiveRegion_union_pos` in
  `blueprint/src/chapter/ch24_peps_ft_normal_union.tex` (preserving both Molnár et al. `tenkz`
  diagrams and retiring the three abstract contraction-chain nodes) and updated the two remaining
  `\uses` references in `ch24_peps_ft_normal_square_rectangular_injectivity.tex` and
  `ch24_peps_ft_normal_square_blocking_and_fundamental.tex`.
- Retired `lem:peps_honeycomb_concrete_partition` in
  `blueprint/src/chapter/ch24_peps_torus_examples.tex`, inlining the short Gram-matrix calculation
  into `lem:peps_honeycomb_general_partition`.
- Updated `docs/paper-gaps/rmp_honeycomb_cluster_injectivity.tex` and
  `docs/paper-gaps/peps_normal_ft_section3_route.tex` to remove retired `\leanid` citations.
- Regenerated the three import aggregators (`TNLean/PEPS/Examples/Cluster.lean`,
  `TNLean/PEPS/FundamentalTheorem/Normal.lean`, `TNLean/PEPS/Graph/Region.lean`).

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). None of
the retired declarations had live callers outside the deleted files and generated aggregators.
