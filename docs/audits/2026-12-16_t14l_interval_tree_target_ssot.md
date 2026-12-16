# Audit: Wave T-14l — Unify Single-Target and Node-Indexed Target Probability & Trim-Tree Engines

- **Date:** 2026-12-16
- **Branch:** `refactor/tnlean-t14l-interval-tree-target-ssot`
- **Scope:** `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/`

## Summary

Wave T-14l collapses the duplicated single-target (`G`) versus node-indexed target-family (`T : ℕ → ℕ → Submodule ℂ ...`) probability and canonical word-trim tree stacks inside `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/` onto two single-source-of-truth (SSOT) modules:

1. **`IntervalTree/IndependentIntervalProbability.lean`:** now owns the general node-indexed target-family engine (`measurableSet_guardedIntervalFailure_independentIntervalTree_of_targets`, `measure_guarded_independentIntervalTree_update_le_of_targets`, `pi_independentIntervalTree_joint_failure_le_of_targets`) and derives the constant-target specializations (`measure_guarded_independentIntervalTree_update_le`, `pi_independentIntervalTree_joint_failure_le`) in two lines via `T := fun _ _ ↦ G`, while preserving the canonical-parent and high-probability complement-to-success bounds (`rankUnitaryHaar_guarded_canonicalIntervalSamplingTree_update_le`, `intervalSamplingMeasure_canonical_tree_joint_failure_le`, `one_sub_le_probMeasure_of_compl_le`, `one_sub_inv_lt_probMeasure_of_inv_sq_compl_le`).
2. **`IntervalTree/CanonicalWordTrimTree.lean`:** now owns the general node-indexed target-family canonical word-trim tree engine (`canonicalWordTrimTreeGoodOfTargets`, `measurableSet_canonicalWordTrimTreeGoodOfTargets`, `intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound`, `intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le`) together with the shared scalar helpers (`clog_two_half_add_one_le`, `samplingFailureBound_mono_dim`, `treeTrimRadius_le_one`), and derives the constant-target `G` declarations (`canonicalWordTrimTreeGood`, `measurableSet_canonicalWordTrimTreeGood`, `intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le_of_bound`, `intervalSamplingMeasure_canonicalWordTrimTreeGood_compl_le`) as 1–2 line specializations (`T := fun _ _ ↦ G`).

All 23 public declaration names, namespaces, universe parameters, and explicit/implicit signatures from the four original files are preserved verbatim.

## Deleted Lean Modules (2) and New Destinations

No retired-module re-export shims or `@[deprecated]` aliases are retained per `docs/project_conventions.md`.

1. **`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/IndependentIntervalTargetProbability.lean`** (186 LOC) → merged into **`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/IndependentIntervalProbability.lean`**:
   - `TNLean.MPS.AreaLaw.ALVV.measurableSet_guardedIntervalFailure_independentIntervalTree_of_targets`
   - `TNLean.MPS.AreaLaw.ALVV.measure_guarded_independentIntervalTree_update_le_of_targets`
   - `TNLean.MPS.AreaLaw.ALVV.pi_independentIntervalTree_joint_failure_le_of_targets`
2. **`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/CanonicalWordTrimTargetTree.lean`** (204 LOC) → merged into **`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/CanonicalWordTrimTree.lean`**:
   - `TNLean.MPS.AreaLaw.ALVV.canonicalWordTrimTreeGoodOfTargets`
   - `TNLean.MPS.AreaLaw.ALVV.measurableSet_canonicalWordTrimTreeGoodOfTargets`
   - `TNLean.MPS.AreaLaw.ALVV.intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le_of_bound`
   - `TNLean.MPS.AreaLaw.ALVV.intervalSamplingMeasure_canonicalWordTrimTreeGoodOfTargets_compl_le`
   - `TNLean.MPS.AreaLaw.ALVV.clog_two_half_add_one_le`
   - `TNLean.MPS.AreaLaw.ALVV.samplingFailureBound_mono_dim`
   - `TNLean.MPS.AreaLaw.ALVV.treeTrimRadius_le_one`

## Caller, Aggregator, and Transitive-Cone Updates

- `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/SoftLDPrintedNodeTree.lean`: replaced `import ...CanonicalWordTrimTargetTree` with `import ...CanonicalWordTrimTree`.
- `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram/LDTreeProgramSpec.lean`: replaced `import ...CanonicalWordTrimTargetTree` (and module docstring mention) with `CanonicalWordTrimTree`.
- `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree.lean`: regenerated via `scripts/generate_import_aggregators.py` (dropped the two deleted module imports).
- `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram/LDTreeCost.lean`: restored the direct `import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LowDensityOutputParameters` required for `shortened_window_le_source_window` (previously received transitively via `UniformBandwidthLDTreeParameters → LDCanonicalTreeOutput` before #11330 retired `LDCanonicalTreeOutput`, surfaced when rebuilding the transitive cone of `LDTreeProgramSpec`).
- `blueprint/` and `docs/paper-gaps/`: zero file-path references to the two deleted filenames existed, and all blueprint `\lean{}` declaration names remain valid unchanged.
