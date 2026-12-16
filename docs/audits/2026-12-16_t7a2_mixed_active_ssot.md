# Audit Note: Wave `T-7a2` — Single-Block `MixedActive` Stack Collapse onto `JointMixedFusionData`

**Date:** 2026-12-16  
**Scope:** `TNLean/MPS/Symmetry/MPOSymmetry/MixedPath/{MPO,Joint}/` and `PhaseClassification/`

## Summary

Collapsed the parallel single-block (`s = 1`) active mixed weak-Hopf realization, spanning,
multi-block, and Böhm–Nill–Szlachányi (BNS) axiom stack (5 Lean modules under `MixedPath/MPO/`,
3,054 LOC) onto the unified multi-block `JointMixedFusionData` framework at `s = 1`, `w ≡ 1`:

1. **Deleted 5 redundant single-block `MixedActive*` files (−3,054 LOC, no deprecated aliases per
   `docs/project_conventions.md`):**
   - `MixedPath/MPO/MixedActiveWeakHopfRealization.lean`
   - `MixedPath/MPO/MixedActiveMultiBlockRealization.lean`
   - `MixedPath/MPO/MixedActiveMultiBlockSpan.lean`
   - `MixedPath/MPO/MixedActiveMultiplicityRealization.lean`
   - `MixedPath/MPO/MixedActiveWeakHopfAxioms.lean`
2. **Created single-block delegation layer (`Joint/JointActiveSingleBlockWeakHopf.lean`):**
   - Added `MPOTensor.WeakHopfRepresentation.reindexPhysical` and `reindexPhysical_tensor` to
     transport any unital `WeakHopfRepresentation` along a physical bijection `e : Fin d ≃ Fin d'`.
   - Added `singleBlockJointPhysEquiv` and `mixedEndpointMPO_eq_jointMixedMPO_reindex`, proving
     entrywise equivalence of `mixedEndpointMPO` and `s = 1` `jointMixedMPO`.
   - Preserved `MixedActiveMultiplicityFusionData` with smart constructors
     `ofLeftEndpointDistinct`, `ofFusionLMatrix`, `ofScalarGramMultOne`, and `ofOneSiteSpan`
     (deriving compressed endpoint normality and mixed gauge-phase separation directly from
     one-site `WordTupleSpanTop M 1` with zero extra hypotheses).
   - Added `MixedActiveMultiplicityFusionData.toJoint`, embedding single-block active fusion data
     into `JointMixedFusionData r 1 (D₀ * D₀) (D₁ * D₁)` at `w ≡ 1`, and delegating
     `weakHopfRepresentation`, `weakHopfRepresentation_tensor`, all 6 `completedParent*` theorems,
     all 5 `enlargedNonunitalWeakHopfRep*` lifts, and all 10 BNS C\*-weak-Hopf axiom theorems.
3. **Weakened `JointMixedFusionBase` separation hypothesis (`Joint/JointMixedWeakHopfRealization.lean`):**
   - Generalized `JointMixedFusionBase.hDistinct₀` (left-endpoint-only separation) to
     `hDistinct : BlocksNotGaugePhaseEquiv (fun a ↦ jointMixedMPO ...)` while preserving
     `blocksNotGaugePhaseEquiv_jointMixedMPO_of_left`, allowing `MixedActiveMultiplicityFusionData.toJoint`
     to embed without adding any hypothesis absent from the one-site-span formulation.
   - Updated all 7 downstream callers across `Joint/` and `PhaseClassification/`.
4. **Relocated surviving general declarations and pruned dead `m = 1` scaffolding:**
   - Hoisted `IsWeakUnitComul`, `IsWeakCounitMul`, `IsBNSWeakHopfData`, and `mixedSectorProj`
     directly into `Joint/JointMixedWeakHopfAxioms.lean`.
   - Relocated the two sharp 1-site dimension obstruction theorems
     (`not_wordTupleSpanTop_one_mixedEndpointMPO_of_lt`,
     `not_wordTupleSpanTop_one_mixedEndpointMPO_two_blocks`) into
     `MPO/MixedEndpointMPONormality.lean`.
   - Removed the dead `m = 1` block-sum specialization (`blockSumAction*`,
     `isBiorthogonalDecomposition_actTensor_blockSum`, `reindex_blockDiagonal_mixedEndpointMPO`)
     from `MPO/MixedEndpointBlockSum.lean`, retaining the arbitrary-multiplicity general theorems
     and `polarSupportMPO_blockSum`.
   - Moved the `MixedActiveMultiplicityFusionData.enlargedNonunitalWeakHopfRep*` delegations out of
     `MPO/NonunitalEnlargedWeakHopf.lean` into `Joint/JointActiveSingleBlockWeakHopf.lean`.

## Retired Declarations

| Retired Declaration | Previous Module | Unified Replacement |
|---------------------|-----------------|---------------------|
| `MixedActiveFusionData`, `MixedActiveFusionData.*` | `MPO/MixedActiveWeakHopfRealization` | `MixedActiveMultiplicityFusionData.ofOneSiteSpan`, `MixedActiveMultiplicityFusionData.*` (`Joint/JointActiveSingleBlockWeakHopf`) |
| `MixedActiveMultiBlockFusionData*` (module removed) | `MPO/MixedActiveMultiBlockRealization` | `MixedActiveMultiplicityFusionData.ofScalarGramMultOne` (`Joint/JointActiveSingleBlockWeakHopf`) |
| `exists_positive_wordTupleSpanTop_mixedEndpointMPO_of_left` | `MPO/MixedActiveMultiBlockSpan` | `exists_positive_wordTupleSpanTop_jointMixedMPO` (`Joint/JointMixedWeakHopfRealization`), `MixedActiveMultiplicityFusionData.exists_positive_wordTupleSpanTop` (`Joint/JointActiveSingleBlockWeakHopf`) |
| `not_wordTupleSpanTop_one_mixedEndpointMPO_*` (moved) | `MPO/MixedActiveMultiBlockSpan` | `MPO/MixedEndpointMPONormality` |
| `blockSumAction*`, `isBiorthogonalDecomposition_actTensor_blockSum`, `reindex_blockDiagonal_mixedEndpointMPO` | `MPO/MixedEndpointBlockSum` | `blockSumMultiplicity*`, `isBiorthogonalDecomposition_actTensor_blockSum_multiplicity`, `reindex_blockDiagonal_mixedEndpointMPO_multiplicity` (`MPO/MixedEndpointBlockSum`) |
| `IsWeakUnitComul`, `IsWeakCounitMul`, `IsBNSWeakHopfData`, `mixedSectorProj` (moved) | `MPO/MixedActiveWeakHopfAxioms` | `Joint/JointMixedWeakHopfAxioms` |
| `IsMixedWordRowIsometry`, `IsMixedWordColIsometry`, `thirdAntipode_of_isMixedWordColIsometry` | `MPO/MixedActiveWeakHopfAxioms` | `IsJointWordRowIsometry`, `IsJointWordColIsometry` (`Joint/JointMixedWeakHopfAxioms`), `MixedActiveMultiplicityFusionData.thirdAntipode_of_isJointWordColIsometry` (`Joint/JointActiveSingleBlockWeakHopf`) |
| `MixedActiveMultiplicityFusionData`, `MixedActiveMultiplicityFusionData.*` (moved) | `MPO/MixedActiveMultiplicityRealization`, `MPO/NonunitalEnlargedWeakHopf`, `MPO/MixedActiveWeakHopfAxioms` | `Joint/JointActiveSingleBlockWeakHopf` |
