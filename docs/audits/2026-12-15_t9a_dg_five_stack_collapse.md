# Audit: Wave T-9a — DegenerateGround Five-Stack Collapse onto `PhysicalDGSampleOnce*` and `FactorDMacroStep`

- **Date:** 2026-12-15
- **Branch:** `refactor/tnlean-t9a-dg-five-stack-collapse`
- **Scope:** `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/{DegenerateGround,EnergyEstimate}/`

## Summary

`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/` accumulated five parallel degenerate-ground-space tree hierarchies targeting the same ALVV Theorem `t:alg1` (`arXiv:1602.08828v2`, lines 1777–1818):

1. **Stack 1a/1b (superseded `D^6 s^3` one-final-trim & fixed-failure `(L+1)^{-2}` canonical stacks):** `PhysicalDGTreeParameters.lean`, `PhysicalDGTreePolynomialBond.lean`, `PhysicalDGTreeWitness.lean`, `PhysicalDGCanonicalParentFailure.lean`, `PhysicalDGCanonicalJointProbability.lean`, `PhysicalDGCanonicalApproximation.lean`, `PhysicalDGCanonicalEnergyApproximation.lean`.
2. **Stack 2 (superseded existential `D^6 s^3` interleaved stack + coupled energy leaf):** `InterleavedTruncationCalibration.lean`, `InterleavedFilterSuppression.lean`, `PhysicalDGInterleavedFamily.lean`, `PhysicalDGInterleavedIteration.lean`, `PhysicalDGInterleavedNode.lean`, `PhysicalDGInterleavedPolynomialBond.lean`, `EnergyEstimate/PhysicalDGTreeEnergyAssignment.lean`, plus the coupled Stack-1b/2 leaves in `EnergyEstimate/SoftWordNodeEnergy.lean` and `EnergyEstimate/BalancedRegionalEnergy.lean`.
3. **Stack 3 (superseded one-final-trim `D^2 s^2` and half-scale `D s^2` stacks):** `DGConstantNodeTreeApproximation.lean`, `DGHalfScaleParameters.lean`, `DGPrintedNodeTree.lean`.

Every source theorem proved by Stacks 1–3 is strictly subsumed by the two surviving canonical SSOT hierarchies:

- **Stack 4 (`DGSampleOnceParameters.lean`, `PhysicalDGSampleOnceTree.lean`, `PhysicalDGSampleOnceOutput.lean`):** single-base sample-once canonical product-Haar interleaved tree with printed node bound `M = D^k s ≤ D s^2` for every `c ≥ 1` and arbitrary per-merge failure `β ∈ (0, 1)`, universal `C_deg U₀¹⁰ / g²` bounds on both polynomial degree and logarithmic prefactor, recursive same-family regional energy estimates (`exists_sampleOnce_root_energy_of_calibrated_words`), and literal printed final refinement step count `⌊10 ‖H‖ / γ log(1/δ)⌋₊`.
- **Stack 5 (`FactorDMacroStep.lean`, `DGAffineFilterRefinement.lean`, `QueryProgram/DGTree*`):** `(L, r, β)`-independent improving family count `D = softLDGenerateCount q w etaLD`, strictly tighter node bound `dim ≤ D s < D s^2`, `(L - 1) β` Borel failure, orthonormal open-MPS Ritz output mutually `δ/2`-close to `G` with energy `≤ E₀ + δ`, polynomial bond dimension, and polynomial `n^{Õ(γ⁻²)}` declared query cost.

## Deleted Files (17 Lean files, 1 Blueprint file) and Relocations

No `@[deprecated]` aliases are retained per `docs/project_conventions.md`.

### Relocated Live Helpers (Zero Signature Changes)
- `Real.log_filter_margin_le`, `Real.interleaved_fourth_power_bound`, `Real.chebyshev_squared_count_tradeoff`: moved from deleted `InterleavedFilterSuppression.lean` into `InterleavedFilterParameters.lean` (its sole live caller `DGSampleOnceParameters.lean` already imports `InterleavedFilterParameters.lean`).

### Deleted Lean Modules (17)
1. `DegenerateGround/PhysicalDGTreeParameters.lean`
2. `DegenerateGround/PhysicalDGTreePolynomialBond.lean`
3. `DegenerateGround/PhysicalDGTreeWitness.lean`
4. `DegenerateGround/PhysicalDGCanonicalParentFailure.lean`
5. `DegenerateGround/PhysicalDGCanonicalJointProbability.lean`
6. `DegenerateGround/PhysicalDGCanonicalApproximation.lean`
7. `LowEnergyAlgorithm/PhysicalDGCanonicalEnergyApproximation.lean`
8. `DegenerateGround/InterleavedFilterSuppression.lean`
9. `DegenerateGround/InterleavedTruncationCalibration.lean`
10. `DegenerateGround/PhysicalDGInterleavedFamily.lean`
11. `DegenerateGround/PhysicalDGInterleavedIteration.lean`
12. `DegenerateGround/PhysicalDGInterleavedNode.lean`
13. `DegenerateGround/PhysicalDGInterleavedPolynomialBond.lean`
14. `DegenerateGround/DGConstantNodeTreeApproximation.lean`
15. `DegenerateGround/DGHalfScaleParameters.lean`
16. `DegenerateGround/DGPrintedNodeTree.lean`
17. `EnergyEstimate/PhysicalDGTreeEnergyAssignment.lean`

### Retired Superseded Declarations in Surviving Modules
- `EnergyEstimate/SoftWordNodeEnergy.lean`: removed `exists_soft_word_node_energy_update` (specialized to Stack 1b/2 `D^12 s^5` precision; general precision theorem `exists_soft_word_node_energy_update_of_precision` retained and used by Stack 4) and `exists_physical_dg_interleaved_tree_with_energy_updates`.
- `EnergyEstimate/BalancedRegionalEnergy.lean`: removed `exists_canonical_interval_root_energy_assignment` and `exists_canonical_root_energy_of_calibrated_words` (hardcoded to Stack 1b `canonicalIntervalSamplingOperation`; superseded by `PhysicalDGSampleOnceOutput.exists_sampleOnce_root_energy_of_calibrated_words`).

### Retained for Wave T-9b
- `DegenerateGround/DGConstantNodeParent.lean` remains untouched in `T-9a` because six modules across `LowDensity/`, `FrustrationFree/`, and `QueryProgram/` still call its `section DGCanonicalNodeEvent` lemmas; these will be consolidated in Wave `T-9b`.
