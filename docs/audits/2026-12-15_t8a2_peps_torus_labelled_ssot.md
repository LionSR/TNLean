# Audit: Wave T-8a2 — PEPS Torus Parent and Dual-Flux Single Source of Truth

**Date:** 2026-12-15
**Scope:** `TNLean/PEPS/Injectivity/` and `TNLean/PEPS/ParentHamiltonian/Torus/`

## Summary

Wave T-8a2 retires the legacy `w, h ≥ 3` simple-graph native, regular, semi-regular,
nonuniform, and dual-flux-detection torus stacks onto the strictly more general
`w, h ≥ 2` labelled-bond torus framework (`TNLean/PEPS/ParentHamiltonian/Torus/Labelled/`).
The uniform `w, h ≥ 3` regular and semi-regular simple-graph ground-space
specializations are preserved directly in `TorusLabelledParentGroundSpace.lean`
as corollaries of the `w, h ≥ 2` labelled theorem (dropping the extraneous
unitarity hypothesis `hU` on the semi-regular representation).

## Deleted Lean Modules (21 files)

### `TNLean/PEPS/Injectivity/CutSpace/` (3 files)
1. `TNLean/PEPS/Injectivity/CutSpace/NativeTorusClosures.lean` — `network_vertexGauge_of_invariant` relocated into `DependentBondLocalInverse.lean`; `w, h ≥ 3` native closure layer superseded by `TorusLabelledClosures.lean` (`w, h ≥ 2`).
2. `TNLean/PEPS/Injectivity/CutSpace/NativeTorusClosureDimension.lean` — superseded by `TorusLabelledClosureDimension.lean` (`w, h ≥ 2`).
3. `TNLean/PEPS/Injectivity/CutSpace/NativeTorusClosureIndependence.lean` — superseded by `TorusLabelledClosureIndependence.lean` (`w, h ≥ 2`).

### `TNLean/PEPS/Injectivity/TorusSector/` (2 files)
4. `TNLean/PEPS/Injectivity/TorusSector/TorusAveragingGInjectiveSite.lean` — superseded by `Labelled/TorusLabelledParentGroundSpace.lean`.
5. `TNLean/PEPS/Injectivity/TorusSector/TorusGraphSeamGauge.lean` — superseded by `Labelled/TorusLabelledPlaquetteParent.lean`.

### `TNLean/PEPS/ParentHamiltonian/Torus/` (16 files)
6. `TNLean/PEPS/ParentHamiltonian/Torus/NativeTorusClosureMembership.lean` — superseded by `Labelled/TorusLabelledClosureMembership.lean` (`w, h ≥ 2`).
7. `TNLean/PEPS/ParentHamiltonian/Torus/NativeTorusParentClassification.lean` — superseded by `Labelled/TorusLabelledNonuniformParent.lean` (`w, h ≥ 2`).
8. `TNLean/PEPS/ParentHamiltonian/Torus/NativeTorusParentSpanning.lean` — superseded by `Labelled/TorusLabelledParentSpanning.lean` (`w, h ≥ 2`).
9. `TNLean/PEPS/ParentHamiltonian/Torus/NonuniformNativeParentClassification.lean` — superseded by `Labelled/TorusLabelledNonuniformParent.lean` (`w, h ≥ 2`).
10. `TNLean/PEPS/ParentHamiltonian/Torus/TorusDependentParentSeamCuts.lean` — superseded by `Labelled/TorusLabelledPlaquetteParent.lean` (`w, h ≥ 2`).
11. `TNLean/PEPS/ParentHamiltonian/Torus/TorusDualFluxDetection.lean` — superseded by `Labelled/TorusLabelledFluxDetection.lean` (`w, h ≥ 2`); `TorusFluxVacuumDensity.lean` switched to `torusLabelledRegular_cutMatrix_ne_zero`.
12. `TNLean/PEPS/ParentHamiltonian/Torus/TorusDualFluxParent.lean` — superseded by `Labelled/TorusLabelledPlaquetteParent.lean` (`w, h ≥ 2`).
13. `TNLean/PEPS/ParentHamiltonian/Torus/TorusFluxStringLocalParent.lean` — 5 period-independent `torusBondPlaquetteHolonomy_torusDualFluxLabels*` lemmas relocated into `TorusNativeFluxHolonomy.lean`; local-parent theorems superseded by `Labelled/TorusLabelledPlaquetteParent.lean`.
14. `TNLean/PEPS/ParentHamiltonian/Torus/TorusInvariantClosureMembership.lean` — superseded by `Labelled/TorusLabelledClosureMembership.lean` (`w, h ≥ 2`).
15. `TNLean/PEPS/ParentHamiltonian/Torus/TorusNonuniformParentSeamCuts.lean` — superseded by `Labelled/TorusLabelledNonuniformParent.lean` (`w, h ≥ 2`).
16. `TNLean/PEPS/ParentHamiltonian/Torus/TorusPlaquetteParentSupport.lean` — superseded by `Labelled/TorusLabelledPlaquetteParent.lean` (`w, h ≥ 2`).
17. `TNLean/PEPS/ParentHamiltonian/Torus/TorusRegularParentCoordinates.lean` — superseded by `Labelled/TorusLabelledParentSpanning.lean` (`w, h ≥ 2`).
18. `TNLean/PEPS/ParentHamiltonian/Torus/TorusRegularParentGroundSpace.lean` — `torusParentKernel_eq_commutingClosureSpan` and `finrank_torusParentKernel` relocated to `Labelled/TorusLabelledParentGroundSpace.lean`.
19. `TNLean/PEPS/ParentHamiltonian/Torus/TorusRegularParentSpanning.lean` — superseded by `Labelled/TorusLabelledParentSpanning.lean` (`w, h ≥ 2`).
20. `TNLean/PEPS/ParentHamiltonian/Torus/TorusSemiRegularParentDimension.lean` — superseded by `Labelled/TorusLabelledParentGroundSpace.lean`.
21. `TNLean/PEPS/ParentHamiltonian/Torus/TorusSemiRegularParentGroundSpace.lean` — `torusParentKernel_eq_commutingClosureSpan_of_isSemiRegular`, `finrank_torusParentKernel_of_isSemiRegular`, `torusParentGroundSpace_eq_commutingClosureSpan_of_isSemiRegular`, and `finrank_torusParentGroundSpace_of_isSemiRegular` relocated to `Labelled/TorusLabelledParentGroundSpace.lean` (without unitarity `hU`).

## Deleted Blueprint Chapter (1 file)

- `blueprint/src/chapter/ch24_peps_dependent_parent_seam_diagrams.tex` — TikZ diagrams illustrating the retired `w, h ≥ 3` native seam-cut layer; removed from `ch24_peps_semiregular_parent_hamiltonians.tex`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All live `w, h ≥ 3` uniform callers
(`MixedGroundProjectorAreaLaw.lean`, `TorusParentGroundStateObservables.lean`,
`QuantumDoubleParentComparison.lean`) continue to use the relocated
specialization theorems in `Labelled/TorusLabelledParentGroundSpace.lean`, while
`TorusFluxVacuumDensity.lean` uses the strictly more general `w, h ≥ 2`
labelled flux detection stack.
