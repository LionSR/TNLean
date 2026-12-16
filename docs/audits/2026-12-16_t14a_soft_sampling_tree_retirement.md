# Audit: Wave T-14a — Retire Gen-0 `PhysicalSoftSamplingData` Resampling-Tree Stack onto Sample-Once & Query-Cost SSOTs

- **Date:** 2026-12-16
- **Branch:** `refactor/tnlean-t14a-soft-sampling-tree-retirement`
- **Scope:** `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/{EnergyEstimate,ImprovingFamily,IntervalTree}/`

## Summary

Wave T-9a (`docs/audits/2026-12-15_t9a_dg_five_stack_collapse.md`) collapsed the five parallel degenerate-ground tree stacks inside `DegenerateGround/` onto two surviving canonical SSOT hierarchies for ALVV Theorem `t:alg1` (`arXiv:1602.08828v2`, lines 1777–1818):

- **Stack 4 (`PhysicalDGSampleOnceOutput.lean`):** single-base sample-once canonical product-Haar interleaved tree with printed node bound `M = D^k s ≤ D s^2`, arbitrary per-merge failure `β ∈ (0, 1)`, universal `C_deg U₀¹⁰ / g²` bounds, recursive same-family width-`49/16` regional energy estimation (`exists_sampleOnce_root_energy_of_calibrated_words`), and literal printed final refinement step count `⌊10 ‖H‖ / γ log(1/δ)⌋₊`.
- **Stack 5 (`FactorDMacroStep.lean`, `DGAffineFilterRefinement.lean`, `QueryProgram/DGTree*`):** `(L, r, β)`-independent improving family count, strictly tighter node bound `dim ≤ D s < D s^2`, `(L - 1) β` Borel failure, orthonormal open-MPS Ritz output mutually `δ/2`-close to `G`, and polynomial `n^{Õ(γ⁻²)}` query cost.

Outside `DegenerateGround/`, a 6-file Generation-0 prototype stack (`PhysicalSoftSamplingData` multi-round `rounds = q * L` resampling tree, fixed `(L+1)^{-2}` failure, coarse `D^2 (L+2)^2` node threshold, and polynomial-order `u^8 / u^{10} / u^{16}` calibration) survived with zero external Lean callers. Wave T-14a retires that entire Gen-0 cone and its two coupled dead leaves in `SoftWordNodeEnergy.lean`.

## Deleted Files (6 Lean files, 6 Blueprint files) and Cleanup

No `@[deprecated]` aliases are retained per `docs/project_conventions.md`.

### Deleted Lean Modules (6)
1. `EnergyEstimate/PhysicalSoftSamplingData.lean` (869 LOC)
2. `EnergyEstimate/SoftTerminalNodeEnergy.lean` (735 LOC)
3. `ImprovingFamily/NativeLongIntervalSoftFamily.lean` (568 LOC)
4. `IntervalTree/CanonicalIntervalRawHistory.lean` (677 LOC)
5. `IntervalTree/CanonicalIntervalResampling.lean` (234 LOC)
6. `IntervalTree/CanonicalIntervalResamplingSelection.lean` (212 LOC)

### Pruned Coupled Gen-0 Declarations in Surviving Modules
- `EnergyEstimate/SoftWordNodeEnergy.lean`: removed `exists_native_soft_terminal_compressed_energy_estimate` and `exists_regional_middle_center_of_child_estimates` (~328 LOC, whose sole caller was deleted `SoftTerminalNodeEnergy.lean`), along with the four imports they alone required (`QICLean.ManyBody.Subspace.Sampling.CanonicalHalfSamplingParent`, `QICLean.Analysis.Projection.RegionalEnergyCalibration`, `QICLean.Analysis.Order.QuadraticScalarShift`, `QICLean.Algebra.Combinatorics.FinSum`). All six remaining public declarations (`exists_adjacent_interval_energy_merge`, `exists_regional_central_energy_estimate`, `IsRegionalLowerEnergyEstimate`, `IsSoftWordEnergyUpdate`, `HasSoftWordNodeEnergyUpdate`, `exists_soft_word_node_energy_update_of_precision`) remain intact for Stack 4.

### Blueprint Cleanup (6 Deleted `.tex` Files, 1 Relocated Live Lemma)
- Relocated the live lemma `lem:unique_ground_state_spectral_span` (`Matrix.IsHermitian.spectralSpanLE_zero_eq_span_singleton`, `Matrix.IsHermitian.zero_mem_spectrum_of_mulVec_eq_zero`, used by `QueryProgram/ALVVQuery.lean` and `QueryProgram/FFTreeProgramSpec.lean`) from `ch35_physical_soft_resampling_tree.tex` into `ch35_alvv_frustration_free_family.tex`.
- Deleted `ch35_physical_soft_resampling_tree.tex`, `ch35_physical_soft_sampling_data.tex`, `ch35_soft_terminal_energy.tex`, `ch35_interval_resampling.tex`, `ch35_interval_original_target_histories.tex`, `ch35_fixed_interval_raw_probability.tex` and removed their `\input` lines from `ch35_aklv_entropy_approximation.tex`, `ch35_physical_dg_reference_space.tex`, and `ch35_gapped_chain_polynomial_filters.tex`.
- Pruned the three dead tail lemmas in `ch35_uniform_physical_soft_improving_family.tex` (`lem:uniform_long_interval_soft_improving_family`, `lem:uniform_native_long_interval_soft_improving_family`, `lem:physical_soft_interval_history`) and `lem:common_collar_filter_words` in `ch35_interval_mpo_transfer.tex`.

### Paper-Gap Notes Updated
- `docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`: dropped retired Gen-0 declarations from the downstream bond list.
- `docs/paper-gaps/alvv16_final_filter_gain.tex`: redirected the physical-tree composition paragraph to Stack 4's `exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy` and `exists_physical_dg_canonical_sampleOnce_ritz_polynomial_with_energy_high_prob`.
- `docs/paper-gaps/alvv16_soft_regional_energy_centering.tex`: removed the obsolete resampling-tree section (already superseded by the preceding sample-once sections).

### Residual Follow-Up Noted (Untouched in T-14a)
Four small multi-round resampling wrappers (`canonicalHalfSampledIntervalParent`, `measurable_projectionMatrix_canonicalHalfSampledIntervalParent`, `canonicalHalfSampledIntervalImage` in `IntervalTrimming/IntervalCollectiveTrimming.lean`, and `isIntervalSpanWithRankBound_canonicalHalfSampledIntervalParent` in `IntervalTrimming/IntervalGenerators.lean`) now have zero callers across `TNLean/`. Because `IntervalCollectiveTrimming.lean` and `IntervalGenerators.lean` sit beneath 65 and 63 transitive importers respectively, they were left untouched in T-14a and can be retired in a focused follow-up when `IntervalTrimming/` is next modified.
