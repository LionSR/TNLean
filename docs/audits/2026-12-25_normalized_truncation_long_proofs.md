# Normalized truncations and long proofs of the operator layer

The declarations of `TNLean/MPS/AreaLaw` and `TNLean/MPS/Operator` with at least seventy lines
were read for a shorter argument with the same statement. The earlier reading of the area law is
`2026-12-25_area_law_long_proofs.md`.

## Shortened

| Declaration | Argument |
|---|---|
| `exists_isOpenMPS_norm_sub_le_of_prefix_bounds`, `exists_normalized_isOpenMPS_of_renyiEntropy_le`, `exists_snakeGridMPS_of_uniformAreaLaw` | normalizing a truncation is one lemma, `IsOpenMPS.exists_norm_eq_one` |
| `exists_etaStructure_reducedBlockState_three_of_isSAL` | the third region is split by `Fin.consEquiv`, so that the coordinates agree by computation |
| `zmodTwo_fullHopf_yet_not_haar`, `IsMPUSimple.blockOp`, `exists_geometric_bound_halfChainComparison_sub_diagonal`, `uniform_approximate_sampled_network_of_sum_le` | the letters of a word are split by `List.ofFn_succ`, the limit of the first factor is the reflected limit of the second, and named copies of constants are gone |

## No shorter argument found

| Declaration | Reason |
|---|---|
| `degeneratePeriodicFilteredPair_properties` | half of it is the statement; each of the seven clauses is one application of a lemma |
| `ChainSweep.exists_preparation_of_gappedGroundState` | sixty lines are the statement; the proof collects the bounds of `exists_preparation_of_local_circuits` |
| `reindex_placeAlong_ringWindow_etaPairBond` | the matrix entries must be compared at the two sites of the bond and at the others |
| `pairGroupoid_canonical_weakHopf_and_haar` | sixteen clauses, each verified on letters |
| `exists_isReduction_of_block_isInjective_of_sameMPV₂Pos` | the reduction is constructed step by step; nothing is repeated |
