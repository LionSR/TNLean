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

## Changed statement

`exists_norm_trace_prod_sub_trace_prod_le_of_reference_bounds` takes a finite family for the
compared matrices and an arbitrary error `ε`. The former statement is the case `ε = √δ`.
