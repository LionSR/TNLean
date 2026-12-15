# Audit: Wave T-4b — Unified QCA Support-Algebra & GNVW Index Layer

**Date:** 2026-12-15
**Scope:** `TNLean/QCA/Automorphism/` and `TNLean/QCA/SupportAlgebra/` (plus Margolus & MPU QCA callers)

## Summary

Following the Wave T-4a unification of one-dimensional quasi-local algebras onto
`SpinSystem` (`X : ℤ → Type*`), this refactor eliminates the parallel
homogeneous (`SpinChain`) vs. site-dependent (`SiteDependentChain`) QCA
propagation, finite-region restriction, support-algebra, adjacent-generation,
and GNVW index stacks. All core definitions and theorems now have a single
canonical implementation in `SpinSystem` / `SpinSystem.PropagatesWithin`, with
`SpinChain.{PropagatesWithin, HasFinitePropagation}` and
`SiteDependentChain.PropagatesWithin` retained as definitional `abbrev`
specializations.

## Deleted Files (10 superseded modules)

1. `TNLean/QCA/SupportAlgebra/SiteIndexedSupportAlgebra.lean`
2. `TNLean/QCA/SupportAlgebra/SupportAlgebraCommutation.lean`
3. `TNLean/QCA/SupportAlgebra/SupportAlgebraGeneration.lean`
4. `TNLean/QCA/SupportAlgebra/SupportAlgebraFactors.lean`
5. `TNLean/QCA/SupportAlgebra/AdjacentSupportGeneration.lean`
6. `TNLean/QCA/SupportAlgebra/CanonicalAdjacentSupportGeneration.lean`
7. `TNLean/QCA/SupportAlgebra/GNVWIndex.lean`
8. `TNLean/QCA/SupportAlgebra/SiteDependentQuasiLocal.lean`
9. `TNLean/QCA/SupportAlgebra/SiteDependentSupportAlgebra.lean`
10. `TNLean/QCA/SupportAlgebra/SiteDependentGNVWIndex.lean`

Replaced by 3 canonical unified modules:
- `TNLean/QCA/SupportAlgebra/ChainPairGeometry.lean`
- `TNLean/QCA/SupportAlgebra/SiteChainSupportAlgebra.lean`
- `TNLean/QCA/SupportAlgebra/SiteChainGNVWIndex.lean`

## Relocated & Retired Public Declarations (no `@[deprecated]` aliases)

Per TNLean's no-alias policy (`CLAUDE.md`, `docs/project_conventions.md`), all
in-repo callers, blueprint tags, and paper-gap `\leanid` citations were
migrated directly without leaving deprecated compatibility aliases:

- **Propagation & restrictions** (`FinitePropagation.lean`, `InversePropagation.lean`, `FiniteLocalRestriction.lean`):
  - `SpinChain.propagatesWithin_iff_{quasiLocalObservable,range_subset,exists_local}` → `SpinSystem.*`
  - `SpinChain.PropagatesWithin.{mono,trans,exists_symmetric_Icc,symm,localRestriction,localRestrictionTo,quasiLocalObservable_localRestriction,quasiLocalObservable_localRestrictionTo,localRestriction_injective,localRestriction_localInclusion,localRestrictionRange,localRestrictionRangeEquiv,bipartiteLocalRestrictionRange,mem_transport_localRestrictionRange_iff}` → `SpinSystem.PropagatesWithin.*`
  - `SpinChain.HasFinitePropagation.{exists_superset,trans,exists_symmetric_Icc,symm}` → `SpinSystem.HasFinitePropagation.*`
  - `SiteDependentChain.PropagatesWithin.{localRestriction,localRestrictionTo,quasiLocalObservable_localRestriction,quasiLocalObservable_localRestrictionTo}` → `SpinSystem.PropagatesWithin.*`
  - Retired `SpinChain.StarSubalgebra.bipartiteReindex` (inlined directly via `bipartiteLocalRestrictionRange`).
  - Retired `SpinChain.Config.disjointTripleEquiv` and `SpinChain.tripartiteLocalAlgebraEquiv{,_localInclusion_left,_localInclusion_right}` (superseded by `ManyBody.regionTripleEquiv` and `SpinSystem.tripartiteLocalAlgebraEquiv{,_localInclusion_left,_localInclusion_right}` in `SiteLocalAlgebra.lean`).
- **Pair geometry & even-pair generation** (`ChainPairGeometry.lean`):
  - `SpinChain.PropagatesWithin.supportRegion_disjoint_or_consecutive` → `SpinChain.supportRegion_disjoint_or_consecutive`
  - `SpinChain.{range_localObservable_biUnion_evenPair_le,iSup_range_localObservable_evenPair,quasiLocalStarAlgHom_ext_evenPair,commute_of_forall_commute_image_evenPair,matrixToQuasiLocalObservable_bipartiteSlice_eq_sum,matrixToQuasiLocalObservable_operatorBlock_eq_sum}` → `SpinSystem.*`
  - `SiteDependentChain.{iSup_range_localObservable_evenPair,commute_of_forall_commute_image_evenPair}` → `SpinSystem.*`
- **Support algebras, factors & adjacent generation** (`SiteChainSupportAlgebra.lean`):
  - All `SpinChain.PropagatesWithin.*` and `SiteDependentChain.PropagatesWithin.*` support-algebra, commutation, norm-closed generation, scalar-center, matrix-factor, adjacent-join-equivalence, adjacent-generation, and matrix-size-product declarations → unified in `SpinSystem.PropagatesWithin.*`.
- **GNVW index** (`SiteChainGNVWIndex.lean`):
  - All `SpinChain.PropagatesWithin.*` and `SiteDependentChain.PropagatesWithin.*` `supportAlgebraMatrixSize*`, `gnvwIndex`, `coe_gnvwIndex_*`, `gnvwIndex_ratio_eq` declarations → unified in `SpinSystem.PropagatesWithin.*`, together with the general sitewise relabeling invariance theorem `SpinSystem.PropagatesWithin.gnvwIndex_relabelConjugate_eq`.
  - Kept `SpinSystem.PropagatesWithin.supportAlgebraMatrixSize_even_{add_one,eq_zero}` for constant-alphabet chains and `SiteDependentChain.{homogQuasiLocalEquiv,homogQuasiLocalEquiv_quasiLocalObservable,propagatesWithin_homogConjugate,gnvwIndex_homogConjugate_eq}`.
