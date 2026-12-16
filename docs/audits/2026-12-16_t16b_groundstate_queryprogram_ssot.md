# Audit: Wave T-16b — Unify Honest-Oracle and Valid-Oracle QueryProgram Proofs

- **Date:** 2026-12-16
- **Branch:** `refactor/tnlean-t16b-groundstate-queryprogram-ssot`
- **Scope:** `TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/`

## Summary

Wave T-16b completes the Wave T-10d unification inside `TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/` by collapsing every duplicated honest-oracle evaluation, correctness, success-probability, and bond-boundedness proof onto the corresponding valid-oracle (`*_of_valid`) single source of truth (SSOT), and factoring the shared Gaussian/sampled valid-oracle cores:

1. **`QueryProgram/ValidOracle.lean`:** moved upstream of `SweepProgram.lean` (importing only `Query.lean`), owning the valid-oracle definition, honest-oracle witness, and net/solver admissibility adapters (`netPointBound`, `netPointBound_mono`, `isAdmissibleSampledFactors_sampledFactors`, `LinearAlgebraQuery.IsValidOracle`, `LinearAlgebraQuery.isValidOracle_honestOracle`, `oracleNets`, `oracleSolver`, `isAdmissibleNet_oracleNets`, `isAdmissibleSolver_oracleSolver`, `card_oracleNets_le`).
2. **`QueryProgram/SweepProgram.lean`:** now owns the valid-oracle step/sweep evaluation, specification, and bond-boundedness theorems (`eval_{extension,feasible_ite,sizeTrimming,bondTrimming,errorReduction,sweepStep}Program_of_valid`, `sweepStepProgram_spec_of_valid`, `sweepProgram_spec_of_valid`, `isLeftOpenMPS_of_mem_eval_sizeTrimmingProgram_of_valid`, `forallQueries_isBondBounded_{sweepStep,sweep}Program_of_valid`) together with the shared step-prefix helpers (`isViableMPS_bondTrimSet_sizeTrimmingProgram_of_valid`, `forallQueries_isBondBounded_sweepStep_of_valid`), and derives every honest-oracle counterpart as a 1-line specialization of `*_of_valid isValidOracle_honestOracle`.
3. **`QueryProgram/GroundStateProgram.lean`:** now owns the shared valid-oracle energy-minimizer theorem (`energyMinimizer_spec_of_valid`), `groundStateProgram_spec_of_valid`, and `forallQueries_isBondBounded_groundStateProgram_of_valid`, deriving `groundStateProgram_spec` and `forallQueries_isBondBounded_groundStateProgram` as 1-line corollaries of `*_of_valid isValidOracle_honestOracle`.
4. **`QueryProgram/SampledProgram.lean`:** absorbed `QueryProgram/ValidOracleSampled.lean`, owns the valid-oracle sampled evaluation, specification, success-probability, and bond-boundedness theorems (reusing `isViableMPS_bondTrimSet_sizeTrimmingProgram_of_valid`, `forallQueries_isBondBounded_sweepStep_of_valid`, and `energyMinimizer_spec_of_valid`), and derives `eval_sampledSweepStepProgram`, `isViableMPS_sampledSweepStep`, `sampledSweep_spec`, `sampledGroundStateProgram_spec`, `measureReal_sampledGroundStateProgram_success`, and `forallQueries_isBondBounded_sampled{SweepStep,Sweep,GroundState}Program` as 1–5 line corollaries of `*_of_valid isValidOracle_honestOracle`.

All pre-existing public declaration names, namespaces, universe parameters, and explicit/implicit signatures across the five original files are preserved verbatim.

## Deleted Lean Module (1) and New Destinations

No retired-module re-export shim or `@[deprecated]` alias is retained per `docs/project_conventions.md`.

1. **`TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/ValidOracleSampled.lean`** (395 LOC) → merged into **`TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/SampledProgram.lean`**:
   - `TNLean.MPS.AreaLaw.isViableMPS_errorReductionSet_of_admissible_sampled`
   - `TNLean.MPS.AreaLaw.eval_sampledSweepStepProgram_of_valid`
   - `TNLean.MPS.AreaLaw.sampledSweepStepProgram_spec_of_valid`
   - `TNLean.MPS.AreaLaw.sampledSweepProgram_spec_of_valid`
   - `TNLean.MPS.AreaLaw.sampledGroundStateProgram_spec_of_valid`
   - `TNLean.MPS.AreaLaw.measureReal_sampledGroundStateProgram_success_of_valid`
   - `TNLean.MPS.AreaLaw.forallQueries_isBondBounded_sampledSweepStepProgram_of_valid`
   - `TNLean.MPS.AreaLaw.forallQueries_isBondBounded_sampledSweepProgram_of_valid`
   - `TNLean.MPS.AreaLaw.forallQueries_isBondBounded_sampledGroundStateProgram_of_valid`

## Relocated Declarations Within Retained Modules

Moved from `QueryProgram/ValidOracle.lean`:
- To `QueryProgram/SweepProgram.lean`: `eval_feasible_ite_of_valid`, `eval_extensionProgram_of_valid`, `eval_sizeTrimmingProgram_of_valid`, `eval_bondTrimmingProgram_of_valid`, `eval_errorReductionProgram_of_valid`, `eval_sweepStepProgram_of_valid`, `sweepStepProgram_spec_of_valid`, `sweepProgram_spec_of_valid`, `isLeftOpenMPS_of_mem_eval_sizeTrimmingProgram_of_valid`, `forallQueries_isBondBounded_sweepStepProgram_of_valid`, `forallQueries_isBondBounded_sweepProgram_of_valid`.
- To `QueryProgram/GroundStateProgram.lean`: `groundStateProgram_spec_of_valid`, `forallQueries_isBondBounded_groundStateProgram_of_valid`.

## Caller, Aggregator, Paper-Gap, and Blueprint Updates

- `TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/Cost.lean`: updated `import ...ValidOracle` → `import ...GroundStateProgram`.
- `TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram/SampledCost.lean`: updated `import ...ValidOracleSampled` → `import ...SampledProgram`.
- `TNLean/MPS/AreaLaw/GroundStateAlgorithm/QueryProgram.lean`: regenerated via `scripts/generate_import_aggregators.py` (removed deleted `ValidOracleSampled` import).
- `docs/paper-gaps/lvv13_cost_model.tex`: updated `\doclink` module anchors from `ValidOracle` / `ValidOracleSampled` to `GroundStateProgram` / `SampledProgram` where relocated.
- `blueprint/src/chapter/ch35_lvv_query_model.tex`: anchored `eval_feasible_ite` (existing honest lemma) and the three shared valid-oracle helpers (`isViableMPS_bondTrimSet_sizeTrimmingProgram_of_valid`, `energyMinimizer_spec_of_valid`, `forallQueries_isBondBounded_sweepStep_of_valid`) with zero removals or renames.
