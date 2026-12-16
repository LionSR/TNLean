# Audit: Low-Density Merge-Tree SSOT Consolidation (`Wave T-9b.2`)

- **Date:** 2026-12-15
- **Scope:** `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/{IntervalTree,IntervalTrimming,LowDensity,DegenerateGround,QueryProgram}/`
- **Motivation:** Retire superseded existential witness trees, hard-clipped merge-tree
  iterations, cubic-$D^6 s^3$ and fixed-bandwidth hard-clipped canonical/printed-node tree
  pipelines, and clipped root refinement — keeping the single canonical fourth-order
  soft-truncated printed-node merge tree (`SoftLDPrintedNodeTree` / `SoftLDPrintedNodeTreeOutput`)
  and single-operator whole-chain raw Chebyshev root refinement (`RawChebyshevRootRefinement`)
  as the single source of truth for ALVV Theorem 6.3 (`t:alg2`).

## Deleted Files (8 Lean modules)

1. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/IntervalSamplingTree.lean`
   — superseded existential witness-tree constructors
   (`exists_balanced_sampled_interval_tree_of_power_bound`,
   `exists_balanced_sampled_interval_tree_of_power`,
   `exists_balanced_sampled_interval_tree`,
   `exists_balanced_sampled_interval_tree_of_family_bound`,
   `exists_balanced_sampled_interval_tree_of_targets_power`,
   `exists_balanced_sampled_interval_tree_of_targets`); replaced by the Borel-measurable
   canonical interval sampling tree in `CanonicalIntervalSamplingTree.lean`.
2. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTrimming/IntervalSampledImage.lean`
   — retired cubic-envelope sampled trim helper (`sampledIntervalTrim`,
   `isIntervalSpanWithRankBound_sampledIntervalTrim`), used only by `IntervalSamplingTree.lean`.
3. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/PhysicalLDTreeNode.lean`
   — retired existential single-node and deterministic low-density merge-tree constructors
   (`exists_measurable_interval_word_image_event`,
   `exists_measurable_interval_word_image_event_of_nested`,
   `physical_ld_tree_node`, `exists_physical_ld_sampled_interval_tree`,
   `exists_physical_ld_sampled_interval_tree_of_clause`).
4. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/PhysicalLDTreeRefinement.lean`
   — retired hard-clipped five-region root refinement and deterministic tree algorithm
   (`exists_physical_ld_root_refinement`,
   `exists_physical_ld_tree_refined_approximation`,
   `exists_low_density_tree_algorithm`); superseded by zero-clipping single-operator raw
   Chebyshev root refinement in `RawChebyshevRootRefinement.lean`.
5. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/LDCanonicalTree.lean`
   — retired hard-clipped fixed-bandwidth cubic-$D^6 s^3$ canonical merge tree
   (`rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested`,
   `exists_physical_ld_canonical_tree_failure_le`).
6. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/LDCanonicalTreeOutput.lean`
   — retired fixed-bandwidth cubic-$D^6 s^3$ tree output and clipped root refinement
   (`ldBasisLogBound`, `ldRefinementGeneratorCount`, `ldRefinedOutputBond`,
   `exists_ld_tree_reference_bond_log_bound`, `HasLDRefinedBondBounds`,
   `HasLDRefinedRitzOutput`, `exists_ld_root_refinement_orthonormal_ritz_output`,
   `HasLDCanonicalTreeWithExplicitRef`, `HasLDCanonicalTreeHighProbOutput`,
   `exists_physical_ld_canonical_tree_output`,
   `exists_physical_ld_canonical_tree_output_exact_margin`,
   `exists_physical_ld_canonical_tree_output_high_prob`,
   `exists_physical_ld_canonical_tree_output_source_buffer_high_prob`).
7. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/LDPrintedNodeTree.lean`
   — retired fixed-bandwidth hard-clipped $D s^2$ printed-node merge tree
   (`ld_printed_node_round_bounds`, `HasLDPrintedNodeTreeWithExplicitRef`,
   `HasLDPrintedNodeTreeHighProbOutput`,
   `exists_physical_ld_canonical_printed_node_tree_failure_le`,
   `exists_physical_ld_printed_node_tree_output`,
   `exists_physical_ld_printed_node_tree_output_exact_margin`,
   `exists_physical_ld_printed_node_tree_output_high_prob`,
   `exists_physical_ld_printed_node_tree_output_source_buffer_high_prob`).
8. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/UniformBandwidthLDTreeOutput.lean`
   — retired bandwidth-uniform hard-clipped canonical and printed-node merge trees
   (`exists_uniform_bandwidth_ld_canonical_tree_output`,
   `exists_uniform_bandwidth_ld_canonical_tree_output_high_prob`,
   `exists_uniform_bandwidth_ld_canonical_tree_output_source_buffer_high_prob`,
   `HasUniformLDPrintedNodeTree`,
   `exists_uniform_bandwidth_ld_printed_node_tree_output`,
   `exists_uniform_bandwidth_ld_printed_node_tree_output_exact_margin`,
   `exists_uniform_bandwidth_ld_printed_node_tree_output_high_prob`,
   `exists_uniform_bandwidth_ld_printed_node_tree_output_source_buffer_high_prob`).

## Excised Declarations in Surviving Modules

- `LowDensity/LowDensityOutputParameters.lean`: retired
  `exists_low_density_tree_algorithm_output` and
  `exists_low_density_tree_algorithm_output_exact_margin` (wrappers around deleted
  `PhysicalLDTreeRefinement`); retained `source_buffer_le_window_shortening`,
  `shortened_window_le_source_window`, and the false-source two-qubit counterexample
  `exists_chain_no_orthonormal_full_window_energy_le`.
- `LowDensity/UniformBandwidthLDTreeParameters.lean`: retired clipped root-refinement
  structures and theorems (`uniformLDRefinementGeneratorCount`,
  `uniformLDRefinedOutputBond`, `HasUniformLDRefinedRitzOutput`,
  `hasUniformLDRefinedRitzOutput_mono_energy`, `uniform_ld_refined_bond_bounds`,
  `exists_uniform_bandwidth_ld_word_family_and_refinement`,
  `exists_uniform_bandwidth_ld_root_refinement_orthonormal_ritz_output`); retained
  `uniformLDBasisLogBound`, `uniformLDBasisLogBound_nonneg`, `uniformLDBasisLogBound_mono`,
  and `exists_uniform_bandwidth_ld_tree_reference_bond_log_bound`.
- `LowDensity/RawChebyshevRootRefinement.lean`: retired the three hard-clipped merge-tree
  composition wrappers (`exists_uniform_bandwidth_ld_printed_node_tree_raw_chebyshev_output`,
  `exists_uniform_bandwidth_ld_printed_node_tree_raw_chebyshev_high_prob`,
  `exists_uniform_bandwidth_ld_printed_node_tree_raw_chebyshev_source_buffer_high_prob`);
  retained the standalone single-operator raw Chebyshev root refinement for all `q ≥ 1`
  (`rawChebyshevRootDegree`, `rawChebyshevRefinedOutputBond`,
  `HasRawChebyshevRefinedRitzOutput`, `hasRawChebyshevRefinedRitzOutput_mono_energy`,
  `rawChebyshev_single_operator_root_closeness`,
  `exists_uniform_bandwidth_raw_chebyshev_root_refinement_orthonormal_ritz_output`), which
  feeds `SoftLDPrintedNodeTreeOutput.lean` and `QueryProgram/LDTreeCost.lean`.

## Relocated Surviving Helpers (Same Namespace & Signatures)

- Moved from `LDCanonicalTreeOutput.lean` to
  `IntervalTree/IndependentIntervalProbability.lean`:
  - `TNLean.MPS.AreaLaw.ALVV.one_sub_le_probMeasure_of_compl_le`
  - `TNLean.MPS.AreaLaw.ALVV.one_sub_inv_lt_probMeasure_of_inv_sq_compl_le`
- Moved from `LDCanonicalTreeOutput.lean` to
  `LowDensity/UniformBandwidthLDTreeParameters.lean`:
  - `TNLean.MPS.AreaLaw.ALVV.ldOutputAccuracy`
  - `TNLean.MPS.AreaLaw.ALVV.spectralSpanLE_ne_bot_nonneg`
  - `TNLean.MPS.AreaLaw.ALVV.one_le_floor_exp_and_log_le`
  - `TNLean.MPS.AreaLaw.ALVV.le_floor_exp_of_log_le`
  - `TNLean.MPS.AreaLaw.ALVV.log_mul_mul_le`
  - `TNLean.MPS.AreaLaw.ALVV.refined_bond_polynomial_and_log_le`
- No deprecated compatibility aliases retained, per `docs/project_conventions.md`.
