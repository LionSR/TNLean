# Shorter proofs in the parent-Hamiltonian chapter

**Date.** 2026-12-25.
**Area.** `TNLean/MPS/ParentHamiltonian`.

This note records the declarations removed or moved in #11464, in #11472 and in the change that
adds the last two sections below, with what replaces them. The statements of the main theorems did
not change. No use of a removed name remains in Lean, the blueprint, the paper-gap notes, the
glossary or the scripts.

## Block intersection (#11472)

The inclusion of the restricted block ground spaces in the block ground space at the next length,
PGVWC07 Theorem 12, is
`MPSTensor.iSup_groundSpace_eq_restriction_intersection_of_wordTupleSpanTop`, with the same
hypotheses as before. The source compares boundary matrices of all blocks at once. The proof now
uses independence of the block ground spaces on the middle interval to treat one block at a time.
The steps of the former route are obsolete and have no successor:

- `pgvwc07LeftBoundaryComponent`, `restrictFirst_pgvwc07LeftBoundaryComponent`,
  `pgvwc07LeftBoundaryComponent_eq_groundSpaceMap`,
  `pgvwc07LeftBoundaryComponent_mem_groundSpace`,
  `pgvwc07_sum_leftBoundaryComponents_mem_iSup_groundSpace`;
- `groundSpaceMap_snoc_trace_boundary`, `groundSpaceMap_cons_trace_boundary`;
- `pgvwc07_trace_decompositions_of_iSup_restrictions`,
  `pgvwc07_blockwise_compatibility_of_trace_decomposition`.

## Trial energy of the uncle Hamiltonian (#11472)

A two-wall trial state is cut at an arbitrary point of the interval over which one wall moves.
This gives the action of the interaction at all four endpoint bonds.

| Removed | Replacement |
|---|---|
| `uncleInteraction_pin_{upper,lower}_{left,right}`, `uncleConfigSegment_contiguous_{start,end}` | `uncleTwoWallTrial_cast_split_first`, `uncleTwoWallTrial_cast_split_second` |
| `uncleInteraction_trial_pin_{first,second,third,fourth}_endpoint`, `uncleInteraction_trial_eq_pinnedEndpointState` | `uncleInteraction_trial_eq_pinnedGlobalState` |
| `uncleTrialPinnedEndpointState`, `withLpMap_cyclicRestrictₗ_pinnedGlobalState_eq` | `uncleTrialPinnedGlobalState`, restricted to the bond |
| `re_inner_hamiltonian_uncleInteraction_trial_le_pinnedEndpoint_norms` | `re_inner_hamiltonian_uncleInteraction_trial_le_pinned_norms` |

`uncleTrialPinnedGlobalState` moved from `UncleEndpointEnergyBound` to `UncleTrialPinnedWalls`.

## Moved with the same name (#11472)

- `physicalObservableTransfer_intertwine`: to `MPS/Transfer/ObservableTransfer.lean`, now for any
  physical alphabet.
- `isLeftCanonical_toTensorFromBlocks_one`: to `MPS/Tensor/DirectSum/BlockAssembly.lean`, now for
  any physical alphabet.
- `norm_quasiLocalState_interval_le`,
  `norm_quasiLocalState_interval_sub_le_projection_compression`: to
  `QuasiLocalState/PrimitiveQuasiLocalUniqueness.lean`.

## Gap theorems (#11464)

| Removed | Replacement |
|---|---|
| `grouped_martingaleDifference_norm_le_of_projector_defect_of_le` | `grouped_martingaleDifference_norm_le_of_projector_defect`, now for every `N ≥ pM` |
| `grouped_hamiltonian_parentChainInteraction_C1` | `sum_range_hamiltonian_restrict_parentChainInteraction_grouped`, an equality of Hamiltonians |
| `grouped_hamiltonian_restrict_parentChainInteraction_C2` | `parentChainInteraction_C2_full_range_norm_sq`, of which it was a case |
| `eventually_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_strict_openGap` | obsolete: the uniform ring gap follows from the uniform gap on open chains and `hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap` |
| `groundSpace_eq_of_gaugeEquiv_smul` | `groundSpace_smul_eq` with `GaugeEquiv.groundSpace_eq` |

## One-step spectator transport

The one-step estimate of Nachtergaele's condition C3 at a fixed volume is the estimate for whole
increments with increment one. Its statement is unchanged. The separate transport of each
projection through the splitting of the right spectators is obsolete:

- `openPrefixGroundProjectionES_conj_rightSpectatorConfigLinearIsometryEquiv`,
  `openPrefixWholeGroundProjectionES_conj_rightSpectatorConfigLinearIsometryEquiv`,
  `openIntervalGroundProjectionES_conj_rightSpectatorConfigLinearIsometryEquiv`,
  `fixedAmbient_martingaleDifference_conj_rightSpectatorConfigLinearIsometryEquiv`,
  `openIntervalGroundProjectionES_comp_martingaleDifference_conj_rightSpectator`: replaced by
  `norm_suffixGroundProjection_comp_prefixDifference_le_active`, which compares only the norms;
- `rightFiber_rightSpectatorConfigLinearIsometryEquiv_one`: `range_leftBoundaryMapES_one`.

`mem_range_leftBoundaryMapES_iff_rightFiber`,
`ker_hamiltonian_prefix_parentChainInteraction_eq_range_leftBoundaryMapES` and
`norm_suffixGroundProjection_comp_prefixDifference_le_active` moved from
`WholeIncrementSpectatorTransport` to `SpectatorTransport`.

## Estimates for the two-wall trial and the periodic line

- The bounds on trials with one wall confined to a site are cases of the new
  `norm_uncleTwoWallTrial_sq_le_trace_mul_trace`. The overlaps with the two ground sectors are one
  estimate up to cyclicity of the trace. The reverse mixed spectral radius follows from the new
  `mixedMapSpectralRadius_comm`. No public name was removed there.
- `periodicMpvLineMap`, `continuous_periodicMpvLineMap_family`,
  `range_periodicMpvLineMap_ne_bot`, `periodicMpvLineMap_injective_of_isInjective`: obsolete, since
  the kernel is stated as a span.
  `ker_hamiltonian_parentRingInteraction_two_eq_range_periodicMpvLineMap` becomes
  `ker_hamiltonian_parentRingInteraction_two_eq_span_mpv`.
- `exists_uniform_pos_toMatrix'_parentInteraction_le_of_compact` moved from
  `Continuity/CompactParentInteractionGap.lean` to `Continuity/OpenParentInteractionGap.lean`, whose
  open-chain theorem repeated its proof.
