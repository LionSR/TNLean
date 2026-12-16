# Audit: Wave T-12b2 — Retire Superseded Conditional PGVWC07 Boundary-Comparison Branch

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/`

## Summary

Wave T-12b2 retires the superseded conditional PGVWC07 boundary-crossing comparison
branch in `MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/` while preserving
100% of live declarations used by the unconditional global change-of-cut and
simultaneous-injectivity-length block-diagonal parent-Hamiltonian ground-space
theorems.

Before the global change-of-cut proof in `BNTBlockDiagonalBoundaryClosing.lean`
(under the unrestricted positive dual fixed-point normalization of
`BNTBlockDiagonalSourceNormalization.lean`) and the simultaneous-injectivity-length
closure in `BlockGroundSpaceAtInjectivityLength.lean` were completed, the library
carried a multi-file conditional branch that reduced the periodic-boundary
ground-space equality to explicit boundary-crossing trace decompositions,
complementary-word matrix identities, or crossing-tail word-span hypotheses (at the
conservative `(L₀ + 1) + 3(r - 1)(L₀ + 1) + 1` bound and the doubly normalized
`Λ_j = 1` specialization). Every declaration in that conditional branch now has zero
live Lean callers outside the retired files and generated aggregator.

## Deleted Lean Modules (5 files)

1. `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BNTBlockDiagonalPGVWCComparison.lean` (768L, 11 public declarations):
   - `MPSTensor.blockDiagonal_boundary_crossing_pgvwc_comparison_of_chainGroundSpace`
   - `MPSTensor.exists_blockDiagonal_boundary_chainGroundSpace_of_pgvwc_comparison_bnt_c1`
   - `MPSTensor.exists_blockDiagonal_boundary_chainGroundSpace_of_crossing_pgvwc_comparison_of_boundary`
   - `MPSTensor.exists_blockDiagonal_boundary_chainGroundSpace_of_crossing_pgvwc_comparison_bnt_c1`
   - `MPSTensor.exists_blockDiagonal_boundary_chainGroundSpace_of_short_crossing_span_bnt_c1`
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_crossing_pgvwc_comparison`
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_eq_iSup_of_crossing_pgvwc_comparison`
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_pgvwc_comparison`
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_eq_iSup_of_pgvwc_comparison`
   - `MPSTensor.ker_parentHamiltonian_toTensorFromBlocks_le_bntMPSVectorSpan_of_pgvwc_comparison`
   - `MPSTensor.ker_parentHamiltonian_toTensorFromBlocks_le_bntMPSVectorSpan_of_crossing_pgvwc_comparison`
   - **Unconditional replacements:** `BNTBlockDiagonalBoundaryClosing.lean`
     (`exists_blockDiagonal_boundary_chainGroundSpace_pgvwc07_of_dualFixedPoint`,
     `chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_pgvwc07_of_dualFixedPoint`,
     `chainGroundSpace_toTensorFromBlocks_eq_iSup_pgvwc07_of_dualFixedPoint`,
     `ker_parentHamiltonian_toTensorFromBlocks_le_bntMPSVectorSpan_pgvwc07_of_dualFixedPoint`,
     `ker_parentHamiltonian_toTensorFromBlocks_eq_bntMPSVectorSpan_pgvwc07_of_dualFixedPoint`)
     and their doubly normalized `_of_global_cut_bnt_c1_pgvwc07` corollaries, plus
     `BlockGroundSpaceAtInjectivityLength.lean`.

2. `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BNTBlockDiagonalTraceDecomposition.lean` (604L, 8 public declarations):
   - `MPSTensor.blockDiagonal_boundary_trace_decomposition_of_pgvwc_comparison`
   - `MPSTensor.blockDiagonal_boundary_component_chainGroundSpace_of_trace_decomposition_of_injective`
   - `MPSTensor.exists_blockDiagonal_boundary_chainGroundSpace_of_trace_decomposition_of_boundary`
   - `MPSTensor.exists_blockDiagonal_boundary_chainGroundSpace_of_pgvwc_comparison_of_boundary`
   - `MPSTensor.exists_blockDiagonal_boundary_chainGroundSpace_of_trace_decomposition_bnt_c1`
   - `MPSTensor.exists_blockDiagonal_boundary_chainGroundSpace_of_trace_decomposition_bnt_c1_span`
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_trace_decomposition`
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_trace_decomposition_bnt_c1_span`
   - **Unconditional replacements:** `BNTBlockDiagonalBoundaryClosing.lean`
     (`exists_blockDiagonal_boundary_chainGroundSpace_pgvwc07_of_dualFixedPoint`,
     `chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_pgvwc07_of_dualFixedPoint`).

3. `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BNTBlockDiagonalCrossingTrace.lean` (497L, 5 public declarations):
   - `MPSTensor.blockDiagonal_boundary_crossing_trace_decomposition_of_sum_mem_iSup`
   - `MPSTensor.blockDiagonal_boundary_crossing_trace_decomposition_of_boundary`
   - `MPSTensor.blockDiagonal_boundary_crossing_trace_decompositions_of_boundary`
   - `MPSTensor.blockDiagonal_boundary_crossing_pgvwc_comparison_of_sum_mem_iSup`
   - `MPSTensor.blockDiagonal_boundary_crossing_component_mem_groundSpace_of_pgvwc_comparison_of_sum_mem_iSup`
   - **Unconditional replacements:** `BNTBlockDiagonalBoundaryClosing.lean`
     (`block_boundary_intertwines_of_cyclicTranslate_sum_groundSpaceMap_eq`,
     `exists_blockDiagonal_boundary_chainGroundSpace_of_global_cut_of_openBoundary`).

4. `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BNTBlockDiagonalLastCrossing.lean` (346L, 7 public declarations):
   - `MPSTensor.lastCrossingComplementWord`
   - `MPSTensor.blockDiagonal_boundary_last_cyclicRestrict_component_eq_leftBoundaryComponent`
   - `MPSTensor.blockDiagonal_boundary_last_cyclicRestrict_sum_eq_leftBoundaryComponents`
   - `MPSTensor.blockDiagonal_boundary_last_coefficients_of_sum_mem_iSup`
   - `MPSTensor.blockDiagonal_boundary_last_cyclicRestrict_component_mem_groundSpace_of_sum_mem_iSup`
   - `MPSTensor.blockDiagonal_boundary_last_coefficients_of_blockDiagonal_chainGroundSpace`
   - `MPSTensor.blockDiagonal_boundary_last_component_mem_groundSpace_of_blockDiagonal_chainGroundSpace`
   - **Unconditional replacements:** `BNTBlockDiagonalBoundaryClosing.lean`
     (`exists_blockDiagonal_boundary_chainGroundSpace_pgvwc07_of_dualFixedPoint`).

5. `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BoundaryClosingCoordinate.lean` (168L, 4 public declarations):
   - `MPSTensor.wrappedMiddleBackground_first_products_eq_of_complement_eq_right_word`
   - `MPSTensor.mirrorMiddleBackground_first_products_eq_of_complement_eq_right_word`
   - `MPSTensor.closure_property_boundary_condition_product_of_window_witnesses_mul_right`
   - `MPSTensor.closure_property_boundary_condition_transport_wrapped_product_of_groundSpaceMap`
   - **Unconditional replacements:** trivial right-multiplication corollaries of
     `TNLean/MPS/Tensor/GroundSpace/BoundaryClosing.lean`, superseded by the
     unconditional normal boundary-closing proofs in
     `BoundaryClosingStripping.lean` and `UniqueGroundState.lean`.

## Pruned Stepping-Stone Declarations (3 modified modules)

1. `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BoundaryMatrixIdentities.lean` (7 live declarations preserved; 1 folded declaration pruned):
   - `MPSTensor.block_matEq_of_blocked_matEq` (previously folded from
     `BoundaryBlockMatEq.lean` in Wave T-11c2; zero Lean callers; superseded by
     the direct unblocked boundary-closing proof in
     `BoundaryClosingStripping.lean` and `BoundaryClosingTraceReconstruction.lean`).

2. `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BNTBlockDiagonalChain.lean` (6 live declarations preserved; 10 dead `Λ = 1` / conservative-bound / conditional stepping stones pruned):
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace_of_ge_of_bnt_directSum_unital_c1` →
     `chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace_pgvwc07_of_dualFixedPoint`
     (and live sharp-bound `..._unital_c1_pgvwc07`)
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_le_iSup_and_iSupIndep_of_bnt_unital_c1` →
     `chainGroundSpace_toTensorFromBlocks_le_iSup_and_iSupIndep_pgvwc07_of_dualFixedPoint`
   - `MPSTensor.exists_unique_sum_groundSpace_of_chainGroundSpace_toTensorFromBlocks_of_bnt_unital_c1` →
     `exists_unique_sum_groundSpace_of_chainGroundSpace_toTensorFromBlocks_pgvwc07_of_dualFixedPoint`
   - `MPSTensor.exists_blockDiagonal_boundary_of_chainGroundSpace_toTensorFromBlocks_of_bnt_unital_c1` →
     `exists_blockDiagonal_boundary_of_chainGroundSpace_toTensorFromBlocks_pgvwc07_of_dualFixedPoint`
     (and live sharp-bound `..._unital_c1_pgvwc07`)
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_two_inclusions_and_iSupIndep_of_bnt_unital_c1` →
     `chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_pgvwc07_of_dualFixedPoint`
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_le_iSup_of_boundary_decomposition` →
     `chainGroundSpace_toTensorFromBlocks_le_iSup_of_blockDiagonal_boundary_groundSpaceMap`
   - `MPSTensor.cyclicRestrictₗ_groundSpaceMap_toTensorFromBlocks_blockDiagonal_eq_sum` →
     dead helper for retired fixed-window comparison
   - `MPSTensor.blockDiagonal_boundary_cyclicRestrict_sum_mem_iSup_groundSpace` →
     dead helper for retired fixed-window comparison
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_bnt_c1_blockBoundary` →
     `chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_pgvwc07_of_dualFixedPoint`
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_bnt_c1_boundary_decomposition` →
     `chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_pgvwc07_of_dualFixedPoint`

3. `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BNTBlockDiagonalCrossing.lean` (5 live public + 2 private declarations preserved; 5 dead conditional stepping stones pruned):
   - `MPSTensor.blockDiagonal_boundary_component_chainGroundSpace_of_complementary_word_identities`
   - `MPSTensor.blockDiagonal_boundary_component_chainGroundSpace_of_complementary_word_identities_of_injective`
   - `MPSTensor.blockDiagonal_boundary_component_chainGroundSpace_of_pgvwc_comparison_of_injective`
   - `MPSTensor.exists_blockDiagonal_boundary_chainGroundSpace_of_complementary_identities_bnt_c1`
   - `MPSTensor.chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_complementary_identities`
   - **Unconditional replacements:** `blockDiagonal_boundary_component_chainGroundSpace_of_boundary_identities`
     (retained in `BNTBlockDiagonalCrossing.lean`) together with the global-cut
     theorems in `BNTBlockDiagonalBoundaryClosing.lean`.

## Blueprint, Paper-Gap & Aggregator Updates

- Regenerated `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix.lean` via
  `python3 scripts/generate_import_aggregators.py`.
- Retired the 47 dead conditional-comparison / stepping-stone blueprint entries and
  trimmed 3 dead `\lean{...}` tags on 2 surviving lemmas across 8 Chapter 13 files:
  `ch13_parent_hamiltonian_block_diagonal.tex`,
  `ch13_parent_hamiltonian_block_diagonal_boundary_crossing_comparisons.tex`,
  `ch13_parent_hamiltonian_block_diagonal_single_block_constraints.tex`,
  `ch13_parent_hamiltonian_block_diagonal_periodic_components.tex`,
  `ch13_parent_hamiltonian_block_diagonal_chain_equality.tex`,
  `ch13_parent_hamiltonian_commuting_gap_rfp_ground_spaces.tex`,
  `ch13_parent_hamiltonian_injective_boundary.tex`, and
  `ch13_parent_hamiltonian_normal_closing_boundary_equations.tex`.
- Updated `docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex` and
  `docs/paper-gaps/README.md` to remove stale `\leanid{...}` tags and file paths
  for the retired conditional declarations while preserving all live algebraic
  $C,D,E$ and global-cut declarations.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All 51 retired declarations had zero live Lean
callers outside the retired branch and generated aggregator, and every surviving
live declaration in `BoundaryMatrixIdentities.lean`, `BNTBlockDiagonalChain.lean`,
`BNTBlockDiagonalCrossing.lean`, `BNTBlockDiagonalSourceNormalization.lean`, and
`BNTBlockDiagonalBoundaryClosing.lean` keeps its exact name and signature.
