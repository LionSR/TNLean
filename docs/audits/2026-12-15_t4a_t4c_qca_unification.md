# Audit Note: Wave T-4a + T-4c — Unified `SpinSystem` QCA Algebra Layer and GNVW Deduplication

Date: 2026-12-15

## Summary

TNLean previously maintained three parallel constructions of finite-region local C⋆-algebras,
directed limits, operator norms, completions, bipartite/tripartite matrix coordinates, commutants,
and translations — `SpinChain`, `SiteDependentChain`, and `SpinLattice` — together with a fourth
private sub-cell local-algebra copy in `SiteDependentSplitRegister.lean` and ~170 lines of
duplicated private GNVW regrouping helpers between `GNVWRegroupingInvariance.lean` and
`GNVWGroupHomomorphism.lean`.

This refactor introduces one canonical `(V : Type*) [DecidableEq V] (X : V → Type*)` layer in
`namespace SpinSystem`, specializes `SpinChain` as a definitionally equal `abbrev` layer (requiring
zero edits to downstream `SpinChain` consumers), collapses `SiteDependentChain`, `SpinLattice`, and
the `SiteDependentSplitRegister` sub-cell copy onto `SpinSystem`, and deduplicates the shared GNVW
helpers.

## New Canonical Modules (`namespace SpinSystem`)

* `TNLean/QCA/LocalAlgebra/SiteLocalAlgebra.lean` — `LocalAlgebra`, `card_regionConfig`,
  `restrictConfig`, `splitConfigEquiv`, `localInclusion` (+ functoriality/injectivity/norm/disjoint
  commutation), `bipartiteLocalAlgebraEquiv`, `tripartiteLocalAlgebraEquiv`,
  `relabelConfigEquiv`/`relabelLocalEquiv`, `siteBijectionConfigEquiv`/`siteBijectionLocalEquiv`.
* `TNLean/QCA/QuasiLocal/SiteQuasiLocal.lean` — `localAlgebraMap`, `instDirectedSystemLocalAlgebra`,
  `AlgebraicLocalAlgebra`, `localObservable`, `algebraicLocalAlgebraLift`, `SupportedIn`,
  `algebraicLocalOperatorNorm` + single global `Norm`/`NormedAddCommGroup`/`NormedRing`/
  `NormedAlgebra ℂ`/`CStarRing` instances, `QuasiLocalAlgebra`, `algebraicToQuasiLocal`,
  `quasiLocalObservable`, `QuasiLocalSupportedIn`, `matrixToQuasiLocalObservable`,
  `bipartiteMatrixToQuasiLocalObservable`, disjoint commutation, `completionEquivOfNormPreserving`,
  `relabelAlgebraicEquiv`/`relabelQuasiLocalEquiv`.
* `TNLean/QCA/QuasiLocal/SiteQuasiLocalCommutant.lean` — singleton/union generation,
  finite-region Weyl-twirl commutant characterization, scalar center, single global
  `instIsCentralQuasiLocalAlgebra`, and `QuasiLocalSupportedIn.inter`.
* Generalized in-place for `[AddCommGroup V]`: `TNLean/QCA/LocalAlgebra/Translation.lean`,
  `TNLean/QCA/QuasiLocal/AlgebraicTranslation.lean`,
  `TNLean/QCA/QuasiLocal/QuasiLocalTranslation.lean`.

## Retired / Relocated Public Declarations (No `@[deprecated]` Aliases)

Per `docs/project_conventions.md`, retired duplicate declarations are removed without retaining
deprecated compatibility aliases:

1. **Duplicate typeclass instances deleted** (replaced by the single global `SpinSystem` instances
   plus Mathlib's `Pi.instFintype` / `Fintype.decidablePiFintype`):
   * `SpinChain.{instFintypeConfig, instDecidableEqConfig, instDirectedSystemLocalAlgebra, instNormAlgebraicLocalAlgebra, instNormedAddCommGroupAlgebraicLocalAlgebra, instNormedRingAlgebraicLocalAlgebra, instNormedAlgebraAlgebraicLocalAlgebra, instCStarRingAlgebraicLocalAlgebra, instIsCentralQuasiLocalAlgebra}`
   * `SiteDependentChain.{instFintypeConfig, instDecidableEqConfig, instDirectedSystemLocalAlgebra, instCStarRingAlgebraicLocalAlgebra, instIsCentralQuasiLocalAlgebra}`
   * `SpinLattice.{instFintypeConfig, instDecidableEqConfig, instDirectedSystemLocalAlgebra, instNormAlgebraicLocalAlgebra, instNormedAddCommGroupAlgebraicLocalAlgebra, instNormedRingAlgebraicLocalAlgebra, instNormedAlgebraAlgebraicLocalAlgebra, instCStarRingAlgebraicLocalAlgebra}`
2. **`SiteDependentChain` duplicates retired onto `SpinSystem.*`**:
   * `SiteDependentChain.{localInclusion, localInclusion_injective, localInclusion_norm, localInclusion_refl, localInclusion_trans, localInclusion_commute_of_disjoint, bipartiteLocalAlgebraEquiv, bipartiteLocalAlgebraEquiv_localInclusion_left, bipartiteLocalAlgebraEquiv_localInclusion_right, tripartiteLocalAlgebraEquiv, tripartiteLocalAlgebraEquiv_localInclusion_left, tripartiteLocalAlgebraEquiv_localInclusion_right, localObservable_localInclusion, localObservable_injective, algebraicLocalAlgebraLift, algebraicLocalAlgebraLift_localObservable, algebraicLocalAlgebra_starAlgHom_ext, algebraicToQuasiLocal, bipartiteMatrixToQuasiLocalObservable, QuasiLocalSupportedIn, norm_quasiLocalObservable, quasiLocalObservable_isometry, quasiLocalObservable_injective, quasiLocalObservable_localInclusion, dense_iUnion_range_quasiLocalObservable, quasiLocalObservable_commute_of_disjoint, QuasiLocalSupportedIn.commute_of_disjoint, bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed, bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed, range_localObservable_union, existsUnique_eq_smul_one_of_commute, quasiLocalAlgebra_center_eq_bot}` → `SpinSystem.*`
3. **`SpinLattice` base-algebra duplicates retired onto `SpinSystem.*`** (in `CubicLatticeSupportCovariance.lean`):
   * `SpinLattice.Config` → `ManyBody.RegionConfig`
   * `SpinLattice.{LocalAlgebra, translateRegion, localInclusion, localTranslation, bipartiteLocalAlgebraEquiv, AlgebraicLocalAlgebra, localObservable, algebraicLocalTranslation, QuasiLocalAlgebra, quasiLocalObservable, quasiLocalTranslation}` → `SpinSystem.*`
4. **Shared GNVW helpers promoted & deduplicated (Wave T-4c)**:
   * `SiteDependentChain.supportEmbeddingEquiv` exposed in `SiteDependentSupportAlgebra.lean` (retiring duplicate `suppEmbEquiv`).
   * `SiteDependentChain.homogQuasiLocalEquiv_range` added to `SiteDependentGNVWIndex.lean` (via `SpinSystem.relabelQuasiLocalEquiv_range`).
   * `SpinChain.quasiLocalBlocking_range` added to `QuasiLocalBlocking.lean`.
   * `SiteDependentChain.{complHom, complHom_eq, mem_starRange_iff, starRange_comp, map_complHom_symm_map, starRange_trans, complEquivMap, regroupQuasiLocalEquiv_map, regroup_range_image, evenSupport_le_leftPair, oddSupport_le_rightPair, embeddedEvenSupportAlgebra_eq_of_split, gnvwIndex_eq_of_regionPreservingEquiv}` exposed in `GNVWRegroupingInvariance.lean` and reused directly in `GNVWGroupHomomorphism.lean`.

## Verification

* Blueprint tags updated cleanly with single ownership across `ch13_spin_chain_observables.tex`,
  `ch28_mpu_qca.tex`, and `ch28_qca_index.tex`; verified zero duplicate tags via
  `scripts/blueprint_lean_sync.py --ci --report-duplicate-tags`.
* Paper-gap `\leanid` citations updated in `docs/paper-gaps/sw04_support_covariance_scope.tex` and
  `docs/paper-gaps/gnvw12_site_dependent_adjacent_generation_scope.tex`; verified via
  `scripts/paper_gap_leanid_sync.py`.
* Import aggregators regenerated via `scripts/generate_import_aggregators.py`.
* Targeted build of all modified QCA modules and downstream `SpinChain` consumers, plus parallel
  strict linter checks (`-DwarningAsError=true`) on all modified `.lean` files.
