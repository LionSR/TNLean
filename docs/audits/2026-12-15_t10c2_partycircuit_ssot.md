# Audit: Wave T-10c2 — Retire `PEPS/Approximation/PartyCircuit/` Directory onto `QICLean.Circuit.Party` & `TNLean.Network`

**Date:** 2026-12-15
**Scope:** `TNLean/PEPS/Approximation/PartyCircuit/`, `TNLean/Network/SampledApproximation/`, `TNLean/PEPS/Approximation/PatchRewrite/`

## Summary

Wave T-10c2 completes the `PartyCircuit/` cleanup left behind after the party
calculus migrated to `QICLean/Circuit/Party/` and tensor-network compression
migrated to `TNLean/Network/`:

- **Preserved Theorem 5.2 with bounded messages verbatim:** Folded
  `UniformMessageGateCompression.lean` (`exists_uniform_message_sampled_network`,
  `exists_uniform_exact_message_sampled_network`) into
  `TNLean/Network/SampledApproximation/DistributedGateMapConstruction.lean`,
  preserving exact `QuantumCircuit.Party.GateMapConstruction.*` names so both
  message-free and message-bearing halves of Theorem 5.2 live together.
- **Folded sole externally-called file:** Folded `PartyGateSourceBound.lean`
  into its sole caller `TNLean/PEPS/Approximation/PatchRewrite/PatchRewriteCircuit.lean`,
  preserving all 6 declaration names verbatim.
- **Deleted 18 superseded stepping-stone modules (−1,421 Lean LOC, 0 external callers)**
  and retired the empty `TNLean/PEPS/Approximation/PartyCircuit/` directory and
  its `PartyCircuit.lean` barrel aggregator, ratcheting `PEPS/Approximation`'s
  small-module ceiling from **15 → 2** (`−13` small modules!).

## Deleted Superseded Stepping-Stone Modules (18 files, 0 external callers)

1. `OriginalCoefficientMajorant.lean` — `OriginalCircuit` twin of QICLean `EffectCircuit.exists_one_le_isExpansionBounded_of_termwise_power_bounds`.
2. `OriginalCircuitGateMaps.lean` — 1-line aliases of `DistributedGateMapConstruction.lean`'s `EffectCircuit.expansionGateMaps` / `DistributedConstruction.toGateMapConstruction`.
3. `NetworkScalarAbsorption.lean` — obsolete `TNLean.PEPS.DependentBondNetwork` wrapper superseded by `TNLean/Network/DistributedContraction/DistributedContractionScalar.lean`.
4. `MessageGateCircuit.lean` — pre-`MessageGateLists` single-gate constructor superseded by QICLean `EffectCircuit.MessageGateLists`.
5. `MessageGateSegmentExpansion.lean` — unused 1-line `simp` lemma (`MessageGate.expand_map_segment`).
6. `ActualSourcePolynomial.lean` — wrapper of QICLean `exists_sourceSample_lifetime_error_le`, superseded by `UniformApproximateSampledNetwork.lean`.
7. `AllPartyBranchLocality.lean` — wrapper of `IncidentSourceWordComparison.partyOp_partialResidual_all_eq_of_incident`.
8. `EndpointWordRestrictionCongruence.lean` — wrapper of QICLean `SourceInventory.partyOp_endpointWord_congr`, bypassed by `Network/IncidentFactor/IncidentSampledEndpointWord.lean`.
9. `LocalSourceSampleCompatibility.lean` — 3-line `Equiv.symm_apply_apply` wrapper bypassed by `Network/IncidentFactor/OriginalGateSamplePhysicalSum.lean`.
10. `SpectatorOwnerExclusion.lean` — 3-line wrapper of QICLean `partyOp_coarsen_apply_of_forall_ne`.
11. `PartialSourceDensity.lean` — arbitrary-coordinate wrapper superseded by QICLean `SourceSampling/PhysicalDensity.lean`.
12. `PurePhysicalCoefficient.lean` — superseded by QICLean `SourceReplacement/Columns.lean`.
13. `WordSelectivePartition.lean` — superseded by QICLean `CorrectedSources/{SelectivePreparation,TensorPartition,BranchOutput}.lean`.
14. `PreparedMatrixNorm.lean`, 15. `SourceBlockMatrix.lean`, 16. `SourceSlotMaps.lean`, 17. `SourceFrameMatrix.lean` — dead 4-file `freeSourceMatrix`/`sourceFrameMatrix` draft cluster superseded by QICLean `SourceReplacement/` & `CorrectedSources/InputFrames`.
18. `PartyPhysicalCoordinates.lean` — early pure-Mathlib prototype superseded by `Protocol/DyadicProtocolFinalReadout.lean` & `Protocol/DyadicProtocolCompression.lean`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). All live declarations (both Theorem 5.2
message-bearing theorems and all 6 `PartyGateSourceBound` declarations) retain
their exact fully-qualified names.
