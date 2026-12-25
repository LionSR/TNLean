# Matrix product state preparation: long proofs

The proofs of at least 80 lines in `TNLean/MPS/Preparation/` were read, except those in
`Inhomogeneous/` and in `Circuit/RingUnblock.lean`.

## Shortened

| Result | Now |
|---|---|
| the three `eventually_one_half_lt_infidelity_of_*` theorems (`Normal/DepthLowerBound.lean`) | consequences of the logarithmic lower bound `exists_log_le_of_infidelity_le_one_half` and its version for normal tensors, which move to this module |
| `exists_blockApproximationError_le_mul` (`Normal/BlockApproximationError.lean`) | one bound on the normalized overlap for two or more blocks |
| the estimates for the overlapping-block counterexample (`BlockSum/OverlappingBlockCounterexample.lean`) | one set of bounds for the two amplitudes |
| `exists_pos_algebraMap_le_blockSumGramLimit_add` and the lower bound in `BlockSum/RelativePositivePart.lean` | both use `Matrix.PosDef.exists_pos_forall_sub_smul_one_posSemidef`, a common lower bound for finitely many positive definite matrices; the first no longer assumes trace one |
| `exists_unequalMERA_every_length` (`Normal/TreeMERARegisters.lean`) | uses the choice of the block length in `exists_preparation_of_block_error_every_length` |
| `exists_log_depth_sectorEncoder_conversion_of_block_approximation` (`SectorEncoder/SectorEncoder.lean`) | uses the same choice, in the form `exists_depth_le_of_block_error` |
| `exists_isUnitaryCircuit_le_log_of_mpvState_ne_zero` (`Normal/LogDepthPreparation.lean`) | one depth estimate for the two circuits |
| the polar trees in `Tree/PolarMerge.lean` and `Tree/SupportedPolarTree.lean` | instances of `IsometryTree.exists_matrix_eq` |
| `exists_isMeasurementConversion_blockIsometryState` | the case of one label and full support of `exists_isMeasurementConversion_sum_blockIsometryState`; it moves to `Measurement/CoherentBlockTreePreparation.lean` |
| `exists_relative_diagonal_deficit_le` (`BlockSum/RelativePolarCompression.lean`) | nonnegative complex numbers handled by the Mathlib lemmas |

## Removed declarations

| Removed | Now |
|---|---|
| `MPSPreparation.tree_height_bound` | `exists_tree_cost_le`, through the common choice of the block length |
| `MPSPreparation.blockIsometryState_eq_mulVec` | `chainBlockIsometryState_eq_mulVec`, of which it was the constant case |

## Read and left

- `SectorEncoder/SectorEncoderRates.lean` and `Measurement/MPSQCccClassification.lean`: the two families in the rate estimates share their parameters, and a statement for one
  family would repeat them; the classification with measurements computes the Kraus operators of an
  explicit circuit.
- `Normal/DepthLogBound.lean` and the prescribed-accuracy theorem at every length: different statements,
  with depth `min(N, q)` and with a prescribed state.
- `Circuit/UnequalRegisterTreeState.lean`: hypothesis lists are repeated, proofs are not.
- `BlockSum/BlockSumUnitary.lean`, `Polar/SequentialFactorization.lean`,
  `Sequential/SequentialTransition.lean`, `Sequential/StaircasePreparation.lean`: explicit isometries and their
  extension to unitaries.
- `BlockSum/GHZSectorParent.lean`, `Correlations/`: explicit counterexamples and direct estimates.
- `Normal/DepthLowerBound.lean` and `Normal/DepthLowerBoundCore.lean` (averaging bound), `Circuit/WindowGHZ.lean`,
  and the estimates in `BlockSum/` for overlapping and repeated blocks: no step occurs twice.
- `Measurement/SupportedBlockApproximation.lean`: the chain of one block needs its support condition, and
  has no counterpart elsewhere.

`Inhomogeneous/InhomogeneousLongRangeTree.lean` constructs the same legs on registers as
`exists_injective_cfg_last_eq_zero`; it can use that lemma when the module is next changed.
