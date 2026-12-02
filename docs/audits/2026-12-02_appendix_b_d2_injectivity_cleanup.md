# Appendix B Definition D.2 Generalization & Duplicate Removal Audit (2026-12-02)

This audit note records the removal of the superseded public wrapper
`MPSTensor.AppendixBStructuralData.hasAppendixD2ParentCommutingHamiltonian_of_tripartite`
and the generalization of
`MPSTensor.AppendixBStructuralData.hasAppendixD2ParentCommutingHamiltonian`
(resolving Issue #11152), in accordance with `docs/project_conventions.md`.

All blueprint tags (`blueprint/src/chapter/ch13_parent_hamiltonian_commuting_gap_appendix_b_commutation.tex`)
and paper-gap citations (`docs/paper-gaps/cpsv16_parent_commuting_hamiltonian_scope.tex`) have been
migrated to the single canonical declaration.

## Removed Public Declaration and Replacement (#11152)

| Removed declaration | Original module | Replacement | Module | Reason |
|---|---|---|---|---|
| `MPSTensor.AppendixBStructuralData.hasAppendixD2ParentCommutingHamiltonian_of_tripartite` | `TNLean/MPS/RFP/AppendixBTripartiteDecorrelation.lean` | `MPSTensor.AppendixBStructuralData.hasAppendixD2ParentCommutingHamiltonian` | `TNLean/MPS/RFP/AppendixBChainCommutation.lean` | Generalized `hasAppendixD2ParentCommutingHamiltonian` off `Fin d` to arbitrary `{α : Type*} [Fintype α]` (omitting `[DecidableEq α]`) and dropped its redundant `hA : Kraus.IsInjective A` hypothesis via `AppendixBStructuralData.isInjective`. The two theorems became identical, so the `_of_tripartite` duplicate was deleted without deprecation. |

## Relocated Declarations (Unchanged Public Names) & Deleted Private Helpers

- `MPSTensor.AppendixBStructuralData.isInjective` and
  `MPSTensor.AppendixBStructuralData.hasOverlappingTwoSiteCommutation_parentInteraction` moved
  upstream from `TNLean/MPS/RFP/AppendixBTripartiteDecorrelation.lean` to
  `TNLean/MPS/RFP/AppendixBChainCommutation.lean` (imported by
  `AppendixBTripartiteDecorrelation.lean`) with unchanged fully qualified names and types; the
  latter now transports pair-lift commutation directly via `LinearEquiv.funCongrLeft` rather than
  through `ManyBody.placeAlong`.
- Private matrix-reindexing helpers `toMatrix'_parentInteraction_reindexPhysical_equiv` and
  `placeAlong_reindex_arrowCongr` in `TNLean/MPS/RFP/AppendixBTripartiteDecorrelation.lean` became
  unused after the simplification and were removed.
