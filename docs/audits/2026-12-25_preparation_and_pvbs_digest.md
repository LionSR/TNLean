# Audit: long proofs in the preparation theorems and the PVBS martingale bound

**Date:** 2026-12-25
**Scope:** `TNLean/MPS/Preparation/`, and in `TNLean/MPS/Examples/` the multi-species PVBS
martingale bound and the `Rep(S₃)` subgroup L-symbols

## Summary

Long proofs were replaced by shorter mathematical arguments. No theorem gained a hypothesis.

## Removed public declarations

None of these is cited in the blueprint or used elsewhere in the library.

| Removed | Replacement |
|---|---|
| `MPSTensor.pvbsMulti_singleSector_goodIgt_le` (`PVBS`) | The abstract Schur-type estimate had one application. The rows are compared directly with the ground-state weights in the proof of the single-sector bound, by `MPSTensor.exists_sum_smul_pvbsMultiOpenGroundState_eq` and `MPSTensor.norm_sq_sum_smul_pvbsMultiAppendVec`. |
| `MPSPreparation.treeLeafOp_apply_nodeCfg` (`Circuit/UnequalRegisterTreeState`) | `MPSPreparation.intervalTreeLeafOp_apply_nodeCfg`, of which it was the case where the leaf isometry depends only on the length of the leaf. |
| `MPSPreparation.treeLevelsOp_apply_nodeCfg` (same module) | `MPSPreparation.intervalTreeLevelsOp_apply_nodeCfg`, in the same way. `MPSPreparation.treeBlockOp_apply` now follows from `MPSPreparation.treeBlockOp_apply_of_forall_nodeLen`, which also replaces a private copy in `Circuit/RingUnblock`. |

## Second pass: examples and two-by-two renormalization

The scope of this pass is the rest of `TNLean/MPS/Examples/`, `TNLean/PEPS/Examples/`, and
`TNLean/PEPS/ParentHamiltonian/Reblocking/NonRegularTwoByTwoRigidity.lean`. Three arguments
account for most of the shortening.

- A trace of a product of matrices is expanded over closed paths once, by
  `Matrix.trace_ofFn_prod_eq_sum_cyclic`, instead of by a separate induction for each tensor.
- An intertwiner is made unitary by its polar isometry `Matrix.polarIso`, instead of by square roots
  constructed inside the proof.
- Tables of coefficient identities that follow from finitely many linear or quadratic relations are
  closed by `grind`, instead of by a list of linear combinations.

| Removed | Replacement |
|---|---|
| `MPOTensor.RescalingStableLengthDependentRFP.prod_smul_vecMulVec_ofFn` and `dotProduct_A_col_step` | Steps of an induction on the chain length. The trace of a cyclic product of rank-one matrices is now computed for every length at once. |

## Third pass: two-by-two renormalization modules

The scope of this pass is `TNLean/PEPS/ParentHamiltonian/Reblocking/`.

- Four proofs, for open rectangles and for cylinders, with one tensor and with site-dependent
  tensors, drew the same consequences from a renormalization step. They are now instances of
  `TNLean.PEPS.physicalStateProduct_factorization_of_step`, which holds for arbitrary families of
  vectors whose pairs of labels all occur.
- The conjugation of an orthogonal projector by a unitary is stated for an arbitrary image subspace
  and used in the four modules that had proved it separately.
- The two obstructions to an operator identity between plaquette Hamiltonians no longer transport
  eigenspaces or estimate products of norms.

| Removed | Replacement |
|---|---|
| `TNLean.PEPS.multRegOpenNet_subspace_map` | `TNLean.PEPS.multRegOpenNet_factorization`, which contains it, and `TNLean.PEPS.physicalStateProduct_factorization_of_step`, which does not refer to a group. |

About fifteen private lemmas in the examples and in `TNLean/PEPS/` that repeated statements of
Mathlib or QICLean were deleted.

## Long proofs read and kept

These proofs exceed sixty lines. No shorter argument was found; their length is the number of cases
or of quantities to be estimated.

| Module | Statement |
|---|---|
| `MPS/Examples/MajumdarGhosh/MajumdarGhoshSpectralGap` | `majumdarGhosh_parentChainInteraction_three_gap`, `majumdarGhosh_ring_two_cut_projection_mul` |
| `MPS/Examples/MajumdarGhosh/MajumdarGhoshOpenGap` | `norm_starProjection_groundSpace_four_eq` |
| `MPS/Examples/AKLT/AKLTOpenRecovery` | `akltParallelRows_recovery_sq_fidelity_le` |
| `MPS/Examples/KitaevChain/KitaevOpenMajorana` | `openState_kitaevTensor_groundSpace_bridge` |
| `MPS/Examples/KramersWannier/KramersWannierCircuit` | `prefix_apply` |
| `MPS/Examples/MultiBlock/Multiplicity`, `Worked` | `matching_left_splitRed_of_span_ne`, `inf_sup_intertwiner_redG_redGt` |
| `MPS/Examples/PVBS/PVBSMultiSpecies` | `pvbsMultiBoundPair_energy` |
| `MPS/Examples/PVBS/PVBSMultiSpeciesSingleSector` | `norm_sq_starProjection_tailGroundSpace_single_le` |
| `MPS/Examples/PVBS/PVBSMultiSpeciesMartingale` | `norm_pvbsMulti_tail_comp_martingaleDifference_le` |
| `MPS/Examples/PVBS/PVBSMultiSpeciesPartition` | `pvbsPartitionFn_mul_sub_union_le` |
| `MPS/Examples/PVBS/PVBSMultiSpeciesPeriodicExactGap` | `re_inner_ring_ge_binary_partition`, `re_inner_ring_block_ge_open` |
| `MPS/Examples/PVBS/WStatePolynomialBound` | `sum_mul_finrank_projRange_le_two_of_blocks` |
| `MPS/Examples/RepS3/RepS3Z2Uniqueness` | `z2E_solution` |
| `MPS/Preparation/Correlations/SimpleDominantCorrelationExpansion` | `jordanCounterexampleTensor_spectrum` |
| `PEPS/Examples/QuantumDouble/QuantumDoubleTorusKernel` | `torusGClosure_quantumDoubleKTensor_eq` |
| `PEPS/Examples/RVB` | `sum_prod_rvbSiteTensor` |
| `PEPS/ParentHamiltonian/Reblocking/SemiRegularTwoByTwoGroundSpace` | `exists_semiRegularTwoByTwoRenormalization_parentGroundSpace` |
| `PEPS/ParentHamiltonian/Reblocking/RegularTwoByTwoDisorderRemoval` | `exists_onSiteUnitary_conj_torusLabelledPlaquetteHamiltonianHet` |

## Changed statement

`exists_norm_trace_prod_sub_trace_prod_le_of_reference_bounds` takes a finite family for the
compared matrices and an arbitrary error `ε`. The former statement is the case `ε = √δ`.
