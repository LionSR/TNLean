# Audit: Wave T-12b9 — Retire Conditional `FiniteGroupDetectorDomainWall` & Unify `SeparateArityCompression`

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/MPU/DomainWall/`, `TNLean/Network/SampledApproximation/`

## Summary

Wave T-12b9 (P9 of Wave T-12b) removes two redundant Lean modules while preserving all live
callers and unconditional/generalized results:

1. **Superseded conditional finite-group detector branch:** `FiniteGroupDetectorCorrected.lean`
   and `FiniteGroupDetectorFBC25.lean` already prove the unconditional line-2108 finite-group
   anomaly detector (including the six-operator $\mathbb{Z}_2$ specialization and the native
   canonical-form-II truncated-symmetry specialization) with zero endpoint-calibration,
   separating-left-inverse, or domain-wall-family hypotheses.
   `FiniteGroupDetectorDomainWall.lean` only proved conditional intermediate-state comparisons
   under explicit step-by-step assumptions and had zero callers outside the generated aggregator
   `TNLean/MPS/MPU/DomainWall.lean`.
2. **Duplicate separate-arity compression wrapper:** `SeparateArityCompression.lean` duplicated
   the proof of `DistributedConstruction.uniform_sampled_network_of_sum_le` in
   `DistributedGateMapConstruction.lean` to keep the gate arity bound `a` separate from the
   party lifetime bound `b` (`a ≤ b`, incidence `2 * b * (a - 1)`). Generalizing
   `DistributedGateMapConstruction.lean` directly to separate `(a, b)` via a single core theorem
   `uniform_sampled_network_of_sum_le_of_arity_lifetime` (with shared `HasSampledOperatorNetwork`
   and `HasSampledPureNetwork` abbreviations) recovers the equal-bound `a = b` theorems (used by
   `DyadicProtocolCompression.lean`) and the separate-arity existential/pure-state theorems (used
   by `ProtocolSweepPlacement.lean` and `ProtocolMPSApproximation.lean`) as concise
   specializations with identical signatures.

## Deleted Lean Modules (2 files)

1. `TNLean/MPS/MPU/DomainWall/FiniteGroupDetectorDomainWall.lean` (246L) — retired
   `MPOTensor.GroupFamily.BlockActionData.detectorTransportWord_mulVec_eq_inv_cyclicInvariant_of_phased_states`,
   `MPOTensor.GroupFamily.BlockActionData.detectorTransportWord_mulVec_eq_inv_cyclicInvariant_of_intermediate_states`,
   `MPOTensor.GroupFamily.BlockActionData.star_dotProduct_detectorTransportWord_eq_inv_cyclicInvariant`,
   `MPOTensor.GroupFamily.BlockActionData.interval_mul_interval_mulVec_mpv_cross_of_canonical_comparisons`,
   and `MPOTensor.GroupFamily.BlockActionData.groupWallString_mulVec_trace_wall` (superseded by
   `TNLean/MPS/MPU/DomainWall/FiniteGroupDetectorCorrected.lean` and
   `TNLean/MPS/MPU/DomainWall/FiniteGroupDetectorFBC25.lean`).
2. `TNLean/Network/SampledApproximation/SeparateArityCompression.lean` (267L) — collapsed into
   `TNLean/Network/SampledApproximation/DistributedGateMapConstruction.lean`. All live
   declarations (`SourceCircuit.card_incidentSourceDensityLinks_le_of_arity_lifetime`,
   `OriginalCircuit.card_incidentPhysicalFirstDensityLinks_le_of_arity_lifetime`,
   `OriginalCircuit.card_participants_toEffectCircuit_le_of_arity`,
   `DistributedConstruction.exists_uniform_sampled_network_of_arity_lifetime`, and
   `DistributedConstruction.exists_uniform_sampled_network_sub_pure_le_of_arity_lifetime`)
   remain available with unchanged names and signatures in
   `TNLean/Network/SampledApproximation/DistributedGateMapConstruction.lean`.

## Caller, Blueprint & Aggregator Updates

- Updated `TNLean/MPS/AreaLaw/SweepPreparation/ProtocolMPSApproximation.lean` and
  `TNLean/MPS/AreaLaw/SweepPreparation/ProtocolSweepPlacement.lean` to import
  `TNLean.Network.SampledApproximation.DistributedGateMapConstruction`.
- Retired the three dead conditional intermediate-state lemmas
  (`lem:mpug_detector_domain_wall_transport`, `lem:mpug_detector_local_wall_comparison`,
  `lem:mpug_detector_first_canonical_crossing`) in
  `blueprint/src/chapter/ch29_finite_group_detector_endpoint.tex`, keeping
  `lem:mpug_detector_conditional_transport`, all counterexample entries, and the unconditional
  line-2108 / canonical-form-II resolution intact. Verified that
  `docs/paper-gaps/gs24_truncation_detector_endpoint_dependence.tex` has zero references to
  `FiniteGroupDetectorDomainWall`.
- Tagged `QuantumCircuit.Party.DistributedConstruction.uniform_sampled_network_of_sum_le_of_arity_lifetime`
  on `thm:peps_separate_arity_compression` in
  `blueprint/src/chapter/ch24_peps_original_compression_sampling.tex` and updated
  `thm:peps_distributed_construction_compression_of_le` to specialize it at $a = b$.
- Regenerated the two affected import aggregators (`TNLean/MPS/MPU/DomainWall.lean` and
  `TNLean/Network/SampledApproximation.lean`).

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). The five
retired conditional detector theorems had zero live callers outside the deleted file and generated
aggregator, and all live separate-arity compression declarations were preserved in place in
`DistributedGateMapConstruction.lean`.
