# Audit: Wave T-8a1 — Retire Common-Bond and `2 × 2`-Only Four-Cut Stacks onto `TorusLabelledNonuniformParent`

- **Date:** 2026-12-15
- **Branch:** `refactor/tnlean-t8a1-four-cut-collapse`
- **Scope:** `TNLean/PEPS/Injectivity/{Closure,CutSpace,TorusSector}/` and `TNLean/PEPS/ParentHamiltonian/Torus/Labelled/TorusLabelledNonuniformParent.lean`

## Summary

Retires two superseded torus four-cut stacks (21 Lean modules, −2,826 LOC gross) onto the fully general labelled-bond torus framework (`TorusLabelledNonuniformParent.lean`, valid for all periods `w, h ≥ 2`, link-dependent virtual alphabets `D e` and semi-regular `U e`, site-dependent finite physical alphabets `Phys v` and `G`-injective `A v`, without common bond dimension, unitarity, or `G`-isometry):

1. **Stack 1 (common-bond four-cut stack, 15 modules, −2,062 LOC):** `TorusCutBoundary`, `TorusCutBoundaryBasis`, `TorusCutClosureMembership`, `TorusCutBondSupport`, `TorusCutCanonicalBondSpan`, `TorusCutClosureReconstruction`, `TorusCutFlatCoefficients`, `TorusCutAverageProjection`, `TorusCutCoefficientExtraction`, `TorusCutLocalInverse`, `TorusCutPhysicalMap`, `TorusCutProjectorExpansion`, `TorusMatchedBondRepresentation`, `TorusMatchedCutClosureMembership`, `TorusMatchedProjectorExpansion`.
2. **Stack 2a (`2 × 2`-only `DependentTorus*` stack, 6 modules, −764 LOC):** `DependentTorusCutSpaces`, `DependentTorusCanonicalClosure`, `DependentTorusClosureTheorem`, `DependentTorusClosureExtraction`, `DependentTorusClosureIndependence`, `DependentTorusClosureDimension`.

## Relocations and Faithful SCP10 Theorem 5.5 Preservation

No `@[deprecated]` aliases are retained per `docs/project_conventions.md`.

- `TNLean.PEPS.TorusBondLabels`: moved unchanged from deleted `TorusCutCoefficientExtraction.lean` into `TorusBondFlatConnection.lean`.
- `TNLean.PEPS.torusSeamGauge`, `torusSeamGauge_horizontal`, `torusSeamGauge_vertical`, `torusSeamGauge_commute`: exposed from the identical private `seamGauge*` definitions already in `TorusClosureSeams.lean`, eliminating the duplicate copy in deleted `TorusMatchedCutClosureMembership.lean`; `TorusBondClosureSeamMovement.lean` now imports `TorusClosureSeams.lean`.
- `TNLean.PEPS.iInf_torusLabelledPlaquetteCutSpace_eq_commutingClosureSpan` (`w, h ≥ 2`), `TNLean.PEPS.torusLabelledFourCutSpace`, `TNLean.PEPS.torusLabelledFourCutSpace_eq_commutingClosureSpan`, and `TNLean.PEPS.finrank_torusLabelledFourCutSpace`: added to `TorusLabelledNonuniformParent.lean` by factoring the common flat-extraction proof already inside `ker_torusLabelledDependentPlaquetteParent_eq_commutingClosureSpan`, preserving SCP10 Theorems 5.5 and 5.9 with the exact minimal hypothesis set (`[Finite G]`, `[∀ v, Finite (Phys v)]`, link-dependent semi-regular `U e`, site-dependent `G`-injective `A v`).

## Blueprint & Docs Updates
- Deleted 4 superseded blueprint files (`ch24_peps_four_cut_common_{boundaries,projectors,reconstruction}.tex`, `ch24_peps_dependent_closure_dimension.tex`) and updated `ch24_peps_semiregular_parent_hamiltonians.tex`, `ch24_peps_full_four_cut_closure.tex`, `ch24_peps_torus_closure_independence.tex`, `ch24_peps_four_cut_labelled_geometry.tex`, and `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
